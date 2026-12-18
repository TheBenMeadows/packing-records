#!/usr/bin/python3
"""Check the compiled cell modules with nanoda, a kernel written in Rust independently of Lean's.

Run from the Lean project directory (the one with lakefile.toml) after the cell modules
of cells_scope.txt are compiled. lean4export writes a batch of modules, with everything
they import, as one export file; nanoda_bin checks every declaration of that file with
the Nat and String extensions on and only propext, Classical.choice and Quot.sound
admitted. The cell modules import the checkers alone, not Mathlib, so an export holds
Lean's core library, the checker and the cells of the batch.

  python3 -I gate/nanoda_run.py plan [--batch-mb MB] [--modules FILE]
                                                       write OUT/batches.tsv: the modules of
                                                       the scope, or of FILE (one per line)
  python3 -I gate/nanoda_run.py sample HEAVY RANDOM S,G,H4,H5,H6,U
                                                       write OUT/sample.txt, a sample of the
                                                       point modules (the function `sample`)
  python3 -I gate/nanoda_run.py run [--par P] [--limit S] [--first B] [--night-only]
  python3 -I gate/nanoda_run.py control MODULE         the planted-change control
  python3 -I gate/nanoda_run.py summary                OUT/summary.json and OUT/modules.tsv
  python3 -I gate/nanoda_run.py held [--night-only]    exit 0 if a batch may start now, else print why, exit 1
  python3 -I gate/nanoda_run.py presence EXPORT MODULE...
                                                       check that EXPORT declares every theorem of the modules
  python3 -I gate/nanoda_run.py verify [--par P] [--until HHMM]
                                                       export each batch of OUT/batches.tsv and run only
                                                       the presence check; OUT/presence.tsv

Settings (environment): NANODA, the nanoda_bin to run; LEAN4EXPORT, the lean4export
executable; OUT, the results directory (default ../nanoda). The toolchain's own
`nanoda_bin` and `leanexport` are used when NANODA or LEAN4EXPORT is not set.

A batch holds modules whose compiled files add up to at most --batch-mb megabytes
(400 by default; one module larger than that is a batch of its own). Batches follow the
order of the scope file. `run` is resumable: a batch with a line in OUT/batches_done.tsv
is skipped. A batch that nanoda rejects is split into single modules, so a failure is
reported for the module that fails. A batch that is killed (by the memory guard, for
example) is split in halves, down to single modules; a single module that is killed or
reaches the time limit has no verdict, which is not a failure of its certificate.

Before nanoda runs on a batch, every theorem of each of its modules (the `theorem` lines
of the module's source, under Packing.Cert.Cells) must be declared in the export. A batch
with a missing theorem is marked MISSING, is not given to nanoda, and is split into single
modules. `control` also runs this check on its export as written (must pass) and on a copy
without the declaration of the module's theorem (must fail).

`control MODULE` takes a Grassmannian module C_m_n_N, whose theorem says that the
certificate has squared chordal distance at least k/10^10. It exports the module and
runs nanoda five times: on the export as written, which must be accepted; on a copy with
k multiplied by 10^6, a false statement, which must be rejected; and on a copy with k - 1,
a weaker true statement, which must be accepted. k must occur exactly once in the export,
and the two changed values not at all: the export stores each literal once, and nanoda
stops on a literal that occurs twice before it checks anything. The last two copies test
the axiom list. In both, the declaration of the theorem ok_m_n_N moves to the end of the
export (no other declaration uses it). In the first it is unchanged and must be accepted;
in the second its proof is `sorryAx T false`, with T the theorem's type, built from three
new expressions, and must be rejected: nanoda leaves sorryAx out of its environment, so
the proof refers to a constant it does not have.

A batch starts only when none of these holds, checked every two minutes: with
`--night-only`, the local hour h has 6 <= h < NIGHT_START (default 18, a whole hour
above 6); the free space under OUT is below MIN_FREE_GB (default 10); the file OUT/PAUSE exists; a CPU package
sensor reads HOT_CPU (default 88 C) or more, or an Apple SMC memory sensor (TM*) HOT_MEM
(default 93 C) or more; Lean, export and checker processes this runner did not start, plus
the batches it is running, number MAX_PROCS (default 3) or more. A batch already running
then finishes.

Time and peak memory (maximum resident set size of the process, from wait4) are recorded
for every export and every nanoda run.
"""
import csv
import glob
import hashlib
import json
import os
import re
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor

OUT = os.path.abspath(os.environ.get('OUT', '../nanoda'))
CELLS = 'Packing/Cert/Cells'
OLEANS = '.lake/build/lib/lean/' + CELLS
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
LOCK = threading.Lock()


def lean_env():
    path = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], check=True,
                          capture_output=True, text=True).stdout.strip()
    lean = subprocess.run(['lake', 'env', 'which', 'lean'], check=True,
                          capture_output=True, text=True).stdout.strip()
    bindir = os.path.dirname(lean)
    env = dict(os.environ, LEAN_PATH=path, PATH=bindir + ':' + os.environ['PATH'])
    return {'env': env, 'nanoda': os.environ.get('NANODA', bindir + '/nanoda_bin'),
            'export': os.environ.get('LEAN4EXPORT', bindir + '/leanexport')}


def measured(cmd, stdout, stderr, env, limit):
    """Run cmd; return (exit code, seconds, peak RSS in GB). Exit code 124 = time limit,
    a negative code = killed by that signal."""
    t0 = time.time()
    with open(stdout, 'wb') as so, open(stderr, 'wb') as se:
        p = subprocess.Popen(['nice', '-n', '5'] + cmd, stdout=so, stderr=se, env=env)
        OURS.add(p.pid)
        timed_out = False
        while True:
            pid, status, ru = os.wait4(p.pid, os.WNOHANG)
            if pid:
                break
            if time.time() - t0 > limit and not timed_out:
                p.kill()
                timed_out = True
            time.sleep(0.5)
    OURS.discard(p.pid)
    rc = 124 if timed_out else os.waitstatus_to_exitcode(status)
    return rc, round(time.time() - t0, 1), round(ru.ru_maxrss / 1e6, 2)


def scope_modules():
    points = {(r['table'], r['cell']): r['module']
              for r in csv.DictReader(open('points_manifest.tsv'), delimiter='\t')}
    mods = []
    for line in open('cells_scope.txt'):
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        table, cell = line.split(':', 1)
        if table == 'grassmannian':
            name = cell.replace('-', '_')
            mods += ['C_' + name, 'L_' + name]
        else:
            mods.append(points[(table, cell)])
    return mods


SEED = 'packing-records nanoda sample 2026-11-21'


def sample(heavy, random, prefixes):
    """The scope modules with a prefix in `prefixes`: the `heavy` largest source files of
    each table (the name breaks a tie) and `random` of the others, those with the smallest
    sha256 of SEED and the module name. The list depends on SEED and the files alone."""
    mods = [m for m in scope_modules() if m.split('_')[0] in prefixes]
    size = {m: os.path.getsize('%s/%s.lean' % (CELLS, m)) for m in mods}
    tables = {}
    for m in mods:
        tables.setdefault(m.split('_')[0], []).append(m)
    picked = set()
    for members in tables.values():
        picked |= set(sorted(members, key=lambda m: (-size[m], m))[:heavy])
    others = sorted((m for m in mods if m not in picked),
                    key=lambda m: hashlib.sha256((SEED + '\n' + m).encode()).hexdigest())
    picked |= set(others[:random])
    os.makedirs(OUT, exist_ok=True)
    with open(OUT + '/sample.txt', 'w') as f:
        for m in sorted(picked, key=lambda m: size[m]):
            f.write(m + '\n')
    print('%d modules of %d -> %s/sample.txt' % (len(picked), len(mods), OUT))


def olean_mb(m):
    return os.path.getsize('%s/%s.olean' % (OLEANS, m)) / 1e6


def plan(batch_mb, listfile):
    os.makedirs(OUT, exist_ok=True)
    mods = [l.strip() for l in open(listfile) if l.strip()] if listfile else scope_modules()
    missing = [m for m in mods if not os.path.exists('%s/%s.olean' % (OLEANS, m))]
    if missing:
        raise SystemExit('%d modules of the scope are not compiled, first: %s'
                         % (len(missing), ' '.join(missing[:5])))
    batches, cur, size = [], [], 0.0
    for m in mods:
        s = olean_mb(m)
        if cur and size + s > batch_mb:
            batches.append(cur)
            cur, size = [], 0.0
        cur.append(m)
        size += s
    if cur:
        batches.append(cur)
    with open(OUT + '/batches.tsv', 'w') as f:
        for i, b in enumerate(batches):
            f.write('b%05d\t%s\n' % (i, ' '.join(b)))
    print('%d modules in %d batches' % (len(mods), len(batches)))


def config(export, path):
    json.dump({'export_file_path': export, 'use_stdin': False, 'num_threads': 1,
               'stack_size_bytes': 1 << 30, 'permitted_axioms': AXIOMS,
               'unpermitted_axiom_hard_error': False, 'nat_extension': True,
               'string_extension': True, 'print_success_message': True}, open(path, 'w'))


def nanoda(tool, export, log, limit):
    """nanoda's exit code, 0 only with its success message; then seconds and peak GB."""
    config(export, export + '.json')
    rc, sec, gb = measured([tool['nanoda'], export + '.json'], log, log + '.err',
                           tool['env'], limit)
    os.remove(export + '.json')
    if rc == 0 and 'no typechecker errors' not in open(log, errors='replace').read():
        rc = 90
    return rc, sec, gb


def free_gb():
    st = os.statvfs(OUT)
    return st.f_bavail * st.f_frsize / 1e9


def hottest(names, label_glob):
    """Highest reading in degrees C of the hwmon or applesmc sensors that match, or 0."""
    hot = 0
    for path in glob.glob(label_glob):
        if any(n in open(path).read() for n in names):
            try:
                hot = max(hot, int(open(path.replace('_label', '_input')).read()) / 1000)
            except (OSError, ValueError):
                pass
    return hot


def too_hot():
    cpu = hottest(['Package', 'Physical'], '/sys/class/hwmon/hwmon*/temp*_label')
    mem = hottest(['TM'], '/sys/devices/platform/applesmc.768/temp*_label')
    return cpu >= int(os.environ.get('HOT_CPU', 88)) or mem >= int(os.environ.get('HOT_MEM', 93))


KERNELS = ('lean', 'lean4export', 'leanexport', 'nanoda_bin', 'leanchecker', 'leanchecker-par', 'lean4lean')
OURS = set()
ACTIVE = [0]
START = threading.Lock()


def foreign_kernels():
    """Lean, export and checker processes on this machine that this runner did not start."""
    n = 0
    for comm in glob.glob('/proc/[0-9]*/comm'):
        try:
            name = open(comm).read().strip()
        except OSError:
            continue
        if name in KERNELS and int(comm.split('/')[2]) not in OURS:
            n += 1
    return n


def held(opts):
    """Why no batch may start now, or None."""
    hour = time.localtime().tm_hour
    if opts['night_only'] and 6 <= hour < int(os.environ.get('NIGHT_START', 18)):
        return 'day'
    if free_gb() < float(os.environ.get('MIN_FREE_GB', 10)):
        return 'disk'
    if os.path.exists(OUT + '/PAUSE'):
        return 'pause file'
    if too_hot():
        return 'heat'
    if foreign_kernels() + ACTIVE[0] >= int(os.environ.get('MAX_PROCS', 3)):
        return 'process limit'
    return None


def check_batch(tool, bid, mods, opts, body=None):
    with START:
        why = held(opts)
        if why:
            print('%s waits: %s, %s' % (bid, why, time.strftime('%Y-%m-%dT%H:%M')), flush=True)
        while why:
            time.sleep(120)
            why = held(opts)
        ACTIVE[0] += 1
    try:
        return (body or check_held_batch)(tool, bid, mods, opts)
    finally:
        with START:
            ACTIVE[0] -= 1


def check_held_batch(tool, bid, mods, opts):
    exp = '%s/%s.ndjson' % (OUT, bid)
    logs = '%s/logs/%s' % (OUT, bid)
    erc, esec, egb = measured([tool['export']] + ['Packing.Cert.Cells.' + m for m in mods],
                              exp, logs + '.export.err', tool['env'], opts['limit'])
    ebytes = os.path.getsize(exp)
    row = {'batch': bid, 'modules': len(mods), 'export_rc': erc, 'export_s': esec,
           'export_gb': egb, 'export_bytes': ebytes}
    missing = []
    if erc == 0:
        expected, found, missing = presence(exp, mods)
        row.update(theorems_expected=expected, theorems_found=found)
        if missing:
            row['missing'] = missing[:20]
    if erc == 0 and not missing:
        nrc, nsec, ngb = nanoda(tool, exp, logs + '.nanoda.log', opts['limit'])
        row.update(nanoda_rc=nrc, nanoda_s=nsec, nanoda_gb=ngb)
        text = open(logs + '.nanoda.log', errors='replace').read()
        found = re.findall(r'(\d+) declar', text)
        row['declarations'] = int(found[-1]) if found else ''
        rc = nrc
    else:
        row.update(nanoda_rc='', nanoda_s='', nanoda_gb='', declarations='')
        rc = erc
    os.remove(exp)
    row['status'] = batch_status(rc, erc, missing)
    row['module_list'] = ' '.join(mods)
    with LOCK:
        with open(OUT + '/batches_done.tsv', 'a') as f:
            f.write(json.dumps(row) + '\n')
    print('%s %s %d modules export %.0fs %.1fGB nanoda %s %s' % (
        bid, row['status'], len(mods), esec, egb, row['nanoda_s'], row['nanoda_gb']), flush=True)
    return row


def batch_status(rc, erc, missing):
    if missing:
        return 'MISSING'
    if rc == 0:
        return 'ok'
    if rc == 124:
        return 'TIMEOUT'
    if rc < 0 or rc == 137:
        return 'KILLED'
    return 'EXPORT-FAIL' if erc != 0 else 'REJECTED'


def module_theorems(mods):
    """The full name of every theorem in the source of each module."""
    names = {}
    for m in mods:
        src = open('%s/%s.lean' % (CELLS, m)).read()
        names[m] = ['Packing.Cert.Cells.' + t for t in re.findall(r'^theorem (\S+) :', src, re.M)]
    return names


def export_theorems(path):
    """The full names of the theorems declared in an export file."""
    parts, thms = {}, []
    with open(path) as f:
        for line in f:
            if line.startswith('{"in":'):
                d = json.loads(line)
                if 'str' in d:
                    parts[d['in']] = (d['str']['pre'], d['str']['str'])
                else:
                    parts[d['in']] = (d['num']['pre'], str(d['num']['i']))
            elif line.startswith('{"thm":'):
                thms.append(json.loads(line)['thm']['name'])

    def full(i):
        out = []
        while i:
            i, part = parts[i]
            out.append(part)
        return '.'.join(reversed(out))
    return {full(i) for i in thms}


def presence(export, mods):
    """(theorems expected, found, missing): every theorem of every module's source must be
    declared in the export. A module whose source has no theorem counts as missing."""
    names = module_theorems(mods)
    have = export_theorems(export)
    missing = [m + ' (no theorem in source)' for m in mods if not names[m]]
    expected = [t for m in mods for t in names[m]]
    absent = [t for t in expected if t not in have]
    return len(expected), len(expected) - len(absent), missing + absent


def report_presence(export, mods):
    expected, found, missing = presence(export, mods)
    print(json.dumps({'expected': expected, 'found': found, 'missing': missing}))
    raise SystemExit(1 if missing else 0)


def verify_batch(tool, bid, mods, opts):
    """Export a batch and check only that its theorems are in the export."""
    exp = '%s/%s.ndjson' % (OUT, bid)
    erc, esec, egb = measured([tool['export']] + ['Packing.Cert.Cells.' + m for m in mods],
                              exp, '%s/logs/%s.export.err' % (OUT, bid), tool['env'],
                              opts['limit'])
    row = {'batch': bid, 'modules': len(mods), 'export_rc': erc, 'export_s': esec,
           'export_bytes': os.path.getsize(exp)}
    if erc == 0:
        expected, found, missing = presence(exp, mods)
        row.update(theorems_expected=expected, theorems_found=found, missing=missing[:20])
    os.remove(exp)
    row['status'] = 'ok' if erc == 0 and not row.get('missing') else 'FAIL'
    with LOCK:
        with open(OUT + '/presence.tsv', 'a') as f:
            f.write(json.dumps(row) + '\n')
    print('%s %s %s/%s' % (bid, row['status'], row.get('theorems_found'),
                           row.get('theorems_expected')), flush=True)
    return row


def verify(opts):
    """verify_batch on each batch of OUT/batches.tsv not yet in OUT/presence.tsv; no new
    export starts at or after the local time opts['until'] (HHMM, 0 = no limit)."""
    tool = lean_env()
    os.makedirs(OUT + '/logs', exist_ok=True)
    done = set()
    if os.path.exists(OUT + '/presence.tsv'):
        done = {json.loads(l)['batch'] for l in open(OUT + '/presence.tsv')}
    todo = [line.rstrip('\n').split('\t') for line in open(OUT + '/batches.tsv')]

    def work(item):
        bid, mods = item
        now = time.localtime()
        if bid in done or (opts['until'] and now.tm_hour * 100 + now.tm_min >= opts['until']):
            return
        check_batch(tool, bid, mods.split(), opts, verify_batch)

    with ThreadPoolExecutor(opts['par']) as ex:
        list(ex.map(work, todo))
    print('finished', flush=True)


def splits(row, mods):
    """Sub-batches to retry after a batch without a verdict for every module."""
    if row['status'] == 'ok' or len(mods) == 1:
        return []
    if row['status'] in ('REJECTED', 'EXPORT-FAIL', 'MISSING'):
        return [[m] for m in mods]
    half = len(mods) // 2
    return [mods[:half], mods[half:]]


def run(opts):
    tool = lean_env()
    os.makedirs(OUT + '/logs', exist_ok=True)
    done = set()
    if os.path.exists(OUT + '/batches_done.tsv'):
        done = {json.loads(l)['batch'] for l in open(OUT + '/batches_done.tsv')}
    todo = []
    for line in open(OUT + '/batches.tsv'):
        bid, mods = line.rstrip('\n').split('\t')
        todo.append((bid, mods.split()))
    if opts['first']:
        todo = todo[:opts['first']]

    def work(item):
        bid, mods = item
        if bid in done:
            return
        row = check_batch(tool, bid, mods, opts)
        for i, sub in enumerate(splits(row, mods)):
            work(('%s.%d' % (bid, i), sub))

    with ThreadPoolExecutor(opts['par']) as ex:
        list(ex.map(work, todo))
    print('finished', flush=True)


def control(module):
    tool = lean_env()
    os.makedirs(OUT + '/logs', exist_ok=True)
    src = open('%s/%s.lean' % (CELLS, module)).read()
    mt = re.search(r'^theorem ok_\w+ : check \d+ \d+ \d+ (\d+) ', src, re.M)
    if not mt:
        raise SystemExit('control: %s has no Grassmannian theorem' % module)
    k = mt.group(1)
    base = '%s/control_%s' % (OUT, module)
    erc, esec, egb = measured([tool['export'], 'Packing.Cert.Cells.' + module],
                              base + '.ndjson', base + '.export.err', tool['env'], 14400)
    if erc:
        raise SystemExit('control: export failed, rc %d' % erc)
    text = open(base + '.ndjson').read()
    lit = '"natVal":"%s"' % k
    n = text.count(lit)
    if n != 1:
        raise SystemExit('control: %s occurs %d times in the export, expected once' % (lit, n))
    cases = [('as-written', k, True), ('k-times-10^6', k + '000000', False),
             ('k-minus-1', str(int(k) - 1), True)]
    for _, value, _ in cases[1:]:
        if '"natVal":"%s"' % value in text:  # the parser rejects a literal that occurs twice
            raise SystemExit('control: %s already occurs in the export' % value)
    cases = [(name, text.replace(lit, '"natVal":"%s"' % value), value, accept)
             for name, value, accept in cases]
    moved, sorry, dropped = sorry_copies(text, 'ok_' + module[2:])
    res_presence = presence_control(base, dropped, module)
    cases += [('theorem-moved', moved, 'ok theorem moved to the end', True),
              ('proof-sorryAx', sorry, 'ok theorem proved by sorryAx', False)]
    res = {'module': module, 'k': k, 'export_s': esec, 'export_gb': egb,
           'export_bytes': len(text), 'tools_sha256': tool_hashes(tool),
           'presence': res_presence, 'cases': []}
    del text
    for name, body, value, accept in cases:
        path = '%s_%s.ndjson' % (base, name)
        open(path, 'w').write(body)
        rc, sec, gb = nanoda(tool, path, '%s/logs/control_%s_%s.log' % (OUT, module, name), 14400)
        os.remove(path)
        err = open('%s/logs/control_%s_%s.log.err' % (OUT, module, name), errors='replace').read()
        verdict = rc == 0 if accept else rc > 0 and rc not in (124, 137)
        res['cases'].append({'case': name, 'literal': value, 'must_accept': accept, 'rc': rc,
                             'seconds': sec, 'peak_gb': gb, 'as_expected': verdict,
                             'stderr': err.strip().split('\n')[-2:]})
    os.remove(base + '.ndjson')
    res['passed'] = (all(c['as_expected'] for c in res['cases'])
                     and all(c['as_expected'] for c in res_presence))
    json.dump(res, open('%s/control_%s.json' % (OUT, module), 'w'), indent=1)
    print(json.dumps(res, indent=1))
    sys.exit(0 if res['passed'] else 1)


def presence_control(base, dropped, module):
    """The presence check on the export as written (must pass) and on a copy without the
    declaration of the module's theorem (must fail)."""
    out = []
    for name, body, accept in (('as-written', None, True), ('theorem-dropped', dropped, False)):
        path = base + '.ndjson'
        if body is not None:
            path = '%s_%s.ndjson' % (base, name)
            open(path, 'w').write(body)
        expected, found, missing = presence(path, [module])
        if body is not None:
            os.remove(path)
        out.append({'case': name, 'must_pass': accept, 'expected': expected, 'found': found,
                    'missing': missing, 'as_expected': (not missing) == accept})
    return out


def sorry_copies(text, theorem):
    """Three copies of an export: the declaration of `theorem` moved to the end; the same
    with its proof replaced by `sorryAx T false`, T the theorem's type; and the export
    without that declaration."""
    def index(pattern, what):
        found = re.findall(pattern, text)
        if len(found) != 1:
            raise SystemExit('control: %s found %d times in the export' % (what, len(found)))
        return found[0]
    thm = index(r'"in":(\d+),"str":\{"pre":\d+,"str":"%s"\}' % theorem, theorem)
    if re.search(r'"const":\{"name":%s,' % thm, text):
        raise SystemExit('control: another declaration uses %s' % theorem)
    line = index(r'\n(\{"thm":\{"all":\[%s\],"levelParams":\[\],"name":%s,"type":\d+,'
                 r'"value":\d+\}\})\n' % (thm, thm), 'the declaration of ' + theorem)
    typ = re.search(r'"type":(\d+)', line).group(1)
    sorry = index(r'"in":(\d+),"str":\{"pre":0,"str":"sorryAx"\}', 'sorryAx')
    boolean = index(r'"in":(\d+),"str":\{"pre":0,"str":"Bool"\}', 'Bool')
    false = index(r'"in":(\d+),"str":\{"pre":%s,"str":"false"\}' % boolean, 'Bool.false')
    false_e = index(r'\{"const":\{"name":%s,"us":\[\]\},"ie":(\d+)\}' % false, 'Bool.false')
    if re.search(r'"const":\{"name":%s,' % sorry, text):
        raise SystemExit('control: the export already uses sorryAx')
    top = max(int(i) for i in re.findall(r'"ie":(\d+)', text))
    moved = text.replace('\n' + line + '\n', '\n', 1).rstrip('\n') + '\n'
    new = ['{"const":{"name":%s,"us":[0]},"ie":%d}' % (sorry, top + 1),
           '{"app":{"arg":%s,"fn":%d},"ie":%d}' % (typ, top + 1, top + 2),
           '{"app":{"arg":%s,"fn":%d},"ie":%d}' % (false_e, top + 2, top + 3),
           re.sub(r'"value":\d+', '"value":%d' % (top + 3), line)]
    return moved + line + '\n', moved + '\n'.join(new) + '\n', moved


def tool_hashes(tool):
    return {k: hashlib.sha256(open(tool[k], 'rb').read()).hexdigest() for k in ('nanoda', 'export')}


def summary():
    rows = [json.loads(l) for l in open(OUT + '/batches_done.tsv')]
    verdict = {}
    for r in rows:  # a split batch comes after its parent, so the last line is the finest
        for m in r['module_list'].split():
            if verdict.get(m) != 'ok':
                verdict[m] = r['status']
    with open(OUT + '/modules.tsv', 'w') as f:
        for m in sorted(verdict):
            f.write('%s\t%s\n' % (m, verdict[m]))
    counts = {}
    for v in verdict.values():
        counts[v] = counts.get(v, 0) + 1
    ok_rows = [r for r in rows if r['status'] == 'ok']
    s = {'modules': len(verdict), 'by_status': counts, 'batches': len(rows),
         'export_seconds': round(sum(r['export_s'] for r in rows)),
         'nanoda_seconds': round(sum(r['nanoda_s'] or 0 for r in rows)),
         'max_export_gb': max(r['export_gb'] for r in rows),
         'max_nanoda_gb': max((r['nanoda_gb'] or 0) for r in rows),
         'max_export_bytes': max(r['export_bytes'] for r in rows),
         'declarations_in_ok_batches': sum(r['declarations'] or 0 for r in ok_rows),
         'theorems_expected_in_ok_batches': sum(r.get('theorems_expected', 0) for r in ok_rows),
         'theorems_found_in_ok_batches': sum(r.get('theorems_found', 0) for r in ok_rows)}
    json.dump(s, open(OUT + '/summary.json', 'w'), indent=1)
    print(json.dumps(s, indent=1))


def report_held(opt):
    why = held(opt)
    print(why or 'free')
    raise SystemExit(1 if why else 0)


def main():
    args = sys.argv[1:]
    if not args:
        raise SystemExit(__doc__)
    opt = {'batch_mb': 400.0, 'par': 1, 'limit': 14400, 'first': 0, 'night_only': False,
           'modules': '', 'until': 0}
    i = 1
    while i < len(args):
        a = args[i]
        if a == '--night-only':
            opt['night_only'] = True
        elif a in ('--batch-mb', '--par', '--limit', '--first', '--modules', '--until'):
            i += 1
            opt[a[2:].replace('-', '_')] = type(opt[a[2:].replace('-', '_')])(args[i])
        else:
            break
        i += 1
    commands = {
        'plan': lambda: plan(opt['batch_mb'], opt['modules']),
        'run': lambda: run(opt),
        'control': lambda: control(args[1]),
        'sample': lambda: sample(int(args[1]), int(args[2]), args[3].split(',')),
        'summary': summary,
        'held': lambda: report_held(opt),
        'presence': lambda: report_presence(args[1], args[2:]),
        'verify': lambda: verify(opt),
    }
    if args[0] not in commands:
        raise SystemExit(__doc__)
    commands[args[0]]()

main()
