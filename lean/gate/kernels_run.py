#!/opt/homebrew/bin/python3
"""Independent checks of the Lean certificates, after Andrew Sutherland's check of a Lean proof
(https://math.mit.edu/~drew/erh/).

Usage (on a Linux host, from any directory):

  python3 -I kernels_run.py setup WORK   network on: clones, Mathlib cache, bubblewrap, lean4lean
  python3 -I kernels_run.py run WORK     every step that runs Lean code, without a network
  python3 -I kernels_run.py finish WORK  after a `run` stopped at STOP_AT past `export`: the
                                         steps it did not record, from the same exports
  python3 -I kernels_run.py plant WORK   one planted failure per check, in scratch copies

WORK holds everything: `repo/` (a clone of this repository at the commit under test),
`pristine/` (a project with this lakefile and manifest and no Lean files, whose packages are
fetched fresh), `proj/` (a copy of `repo/lean/` that builds against a copy of those packages),
`tools/`, `exports/`, `logs/` and `summary.json`. The summary is the file to copy to
`gate/summaries/kernels_<version>.json`.

Environment: LEAN_TC is the toolchain directory of `lean-toolchain` (holding bin/lake, bin/lean
and the checkers that ship with Lean). LEGACY_PACKAGES, if set, is a `.lake/packages` directory
that earlier certificate runs built against; it is hashed and compared, never written.
MAX_LEAN (default 3) bounds the Lean, checker and kernel processes on the host, this run's and
any other job's. STOP_AT (HH:MM, local time) stops the run from starting new Lean work after
that time; the phase then prints STOPPED and exits 3, never DONE. A phase that ends with a
step that did not pass (for `plant`, a planted case that did not go red for the planted change)
prints FAILED and the names, and exits 1. `run` starts by dropping every earlier result except
the setup steps.

The checks:
  proj_matches    proj/ holds the sources of repo/lean/
  net_probe       a TCP connection inside the wrapper of the Lean steps finds no network
  scan            source scan of lean/ outside the challenge stubs (and of lakefile.toml) for
                  sorry, axiom, native_decide, run_cmd, implemented_by, extern, csimp, opaque
                  and more; any symbolic link is a hit
  pristine        each package at its manifest revision with a clean git tree, the same
                  source files and compiled files in pristine/, proj/ and LEGACY_PACKAGES
  deps_rebuild    the packages other than Mathlib and ProofWidgets rebuilt from source, the
                  compiled files equal to those of the cache
  challenge_pristine  Challenge compiled in pristine/, against the fresh packages
  replay          leanchecker and lean4lean (built from LEAN4LEAN), each module of the
                  comparator's scope alone
  export_kernels  leanexport of Challenge and Solution; Lean's default and paranoid kernels,
                  lean4lean, nanoda, con-leche and con-ron (those shipped with the toolchain)
                  on the solution export, less the kernels of NOT_RUN_KERNELS
  comparator      `lake comparator` from the two exports, with the external kernels named in
                  the configuration, in its bubblewrap sandbox
  unchanged       `git status --porcelain` of repo/ empty, the sources of proj/ and the
                  package hashes as before
"""
import hashlib
import json
import os
import re
import shutil
import socket
import subprocess
import sys
import threading
import time

LEAN4LEAN = ('https://github.com/digama0/lean4lean', 'b3ad4b39d94526395d2f39682208c7bd6fb0c1f3')
REPO_URL = 'https://github.com/TheBenMeadows/packing-records'
CELLS_G = ['3-1-43']
CELLS_P = ['game-of-sloanes:3-24', 'spherical-codes:6-138', 'packomania-hsp4:30',
           'packomania-hsp5:39', 'packomania-hsp6:16', 'packomania-scu:135']
REBUILD = ['batteries', 'Qq', 'aesop', 'plausible', 'importGraph', 'LeanSearchClient']
# Free disk an export must find before it starts: the solution export is about 6.5 GB, and a
# full disk stops every other job on the host.
EXPORT_MIN_FREE_GB = 16
PATTERNS = ['sorry', 'admit', 'axiom', 'native_decide', 'run_cmd', 'run_tac', 'run_elab',
            'implemented_by', 'extern', 'csimp', 'opaque', 'unsafe', 'ofReduceBool',
            'ofReduceNat', 'trustCompiler', 'skipKernelTC', 'byAsSorry', '#eval', '#exit',
            'initialize', 'builtin_initialize', 'leanOptions', 'moreLeanArgs']
# Names that are reached qualified (`debug.skipKernelTC`, `Lean.ofReduceBool`): a dot before them
# still counts. Before a keyword a dot means a constructor such as `.opaque`, not the keyword.
QUALIFIED = ('ofReduceBool', 'ofReduceNat', 'trustCompiler', 'skipKernelTC', 'byAsSorry')
CHALLENGE_STUBS = ('Challenge.lean', 'Challenge/', 'ChallengeCube10.lean')
KERNEL_PROCS = ('lean', 'leanchecker', 'leanchecker-paranoid', 'lean4lean', 'leanexport',
                'nanoda_bin', 'con-leche', 'con-ron')
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']


class Stop(Exception):
    """The run must not start more Lean work (time window or a missing input)."""


class Run:
    def __init__(self, work):
        self.work = os.path.abspath(work)
        self.tc = os.environ.get('LEAN_TC', '')
        self.max_lean = int(os.environ.get('MAX_LEAN', '3'))
        self.stop_at = os.environ.get('STOP_AT', '')
        self.path = os.path.join(self.work, 'summary.json')
        self.s = json.load(open(self.path)) if os.path.exists(self.path) else {'steps': {}}
        for d in ('logs', 'exports', 'tools', 'scratch'):
            os.makedirs(self.p(d), exist_ok=True)
        self.env = dict(os.environ, PATH=os.path.join(self.tc, 'bin') + ':' + os.environ['PATH'],
                        LEAN_NUM_THREADS=str(self.max_lean))
        self.peak = 0
        self.memo = {}

    def p(self, *a):
        return os.path.join(self.work, *a)

    def save(self):
        with open(self.path, 'w') as f:
            json.dump(self.s, f, indent=1, sort_keys=True)

    def record(self, name, ok, t0, **kw):
        kw.update(status='pass' if ok else 'fail', seconds=round(time.time() - t0, 1))
        self.s['steps'][name] = kw
        self.save()
        print('== %s %s %.0fs %s' % (name, kw['status'], kw['seconds'],
                                      json.dumps({k: v for k, v in kw.items()
                                                  if k not in ('status', 'seconds')})[:300]),
              flush=True)
        return ok

    def not_run(self, name, reason):
        self.s['steps'][name] = {'status': 'not run', 'reason': reason}
        self.save()
        print('== %s not run: %s' % (name, reason), flush=True)

    # Processes ---------------------------------------------------------------------------

    def lean_count(self):
        n = 0
        for name in KERNEL_PROCS:
            r = subprocess.run(['pgrep', '-c', '-x', name], capture_output=True, text=True)
            n += int(r.stdout.strip() or 0)
        return n

    def wait_slot(self, need=1):
        """Block until `need` more kernel processes keep the host at MAX_LEAN or fewer."""
        while True:
            if self.stop_at and time.strftime('%H:%M') >= self.stop_at:
                raise Stop('past STOP_AT %s' % self.stop_at)
            if self.lean_count() + need <= self.max_lean:
                return
            time.sleep(20)

    def sh(self, name, cmd, cwd=None, net=False, stdout=None, timeout=None):
        """Run `cmd` with bash, without a network unless `net`; log to logs/<name>.log."""
        log = self.p('logs', name + '.log')
        if not net:
            cmd = 'unshare -n --map-current-user bash -c %s' % shq(cmd)
        t0 = time.time()
        with open(log, 'w') as lf:
            lf.write('+ %s\n' % cmd)
            lf.flush()
            out = open(stdout, 'w') if stdout else lf
            try:
                rc = subprocess.run(cmd, shell=True, cwd=cwd, env=self.env, stdout=out,
                                    stderr=lf, executable='/bin/bash', timeout=timeout).returncode
            except subprocess.TimeoutExpired:
                rc = 124
            finally:
                if stdout:
                    out.close()
        return rc, round(time.time() - t0, 1), tail(log)

    def watch_peak(self):
        """Sample the kernel-process count every 2 s; keeps the largest seen in self.peak."""
        def loop():
            while True:
                self.peak = max(self.peak, self.lean_count())
                time.sleep(2)
        threading.Thread(target=loop, daemon=True).start()


def shq(s):
    return "'" + s.replace("'", "'\\''") + "'"


def tail(path, n=12):
    try:
        with open(path, errors='replace') as f:
            return f.read()[-3000:].splitlines()[-n:]
    except OSError:
        return []


def sha_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def tree_hash(root, want):
    """sha256 over the relative path and sha256 of every file under root that `want` accepts,
    and the count of those files. A symbolic link (to a file or a directory) is hashed as its
    target path, so adding or retargeting one changes the hash."""
    h, n = hashlib.sha256(), 0
    for d, dirs, fs in os.walk(root):
        dirs.sort()
        for f in sorted(fs + [x for x in dirs if os.path.islink(os.path.join(d, x))]):
            full = os.path.join(d, f)
            rel = os.path.relpath(full, root)
            if not want(rel):
                continue
            if os.path.islink(full):
                h.update(rel.encode() + b'\0link\0' + os.readlink(full).encode())
            else:
                h.update(rel.encode() + b'\0' + bytes.fromhex(sha_file(full)))
            n += 1
    return {'sha256': h.hexdigest(), 'files': n}


# The compiled files Lean loads for a module: the public .olean, and with the module system
# the .olean.private and .olean.server parts and the compiled IR.
COMPILED = ('.olean', '.olean.private', '.olean.server', '.ir')


def olean_files(root):
    """{relative path: sha256} of the compiled files (COMPILED) of one package."""
    out = {}
    for d, _, fs in os.walk(os.path.join(root, '.lake', 'build', 'lib', 'lean')):
        for f in fs:
            if f.endswith(COMPILED):
                full = os.path.join(d, f)
                out[os.path.relpath(full, root)] = sha_file(full)
    return out


def module_names(files):
    """Module names of the .olean files among the relative paths `files`."""
    lib = os.path.join('.lake', 'build', 'lib', 'lean') + os.sep
    return sorted(f[len(lib):-len('.olean')].replace(os.sep, '.') for f in files
                  if f.startswith(lib) and f.endswith('.olean'))


def is_source(rel):
    top = rel.split(os.sep)[0]
    return top not in ('.lake', '.git')


def is_olean(rel):
    return rel.startswith(os.path.join('.lake', 'build', 'lib', 'lean')) and rel.endswith(COMPILED)


def package_hashes(pkgdir):
    """{package: {'source': ..., 'olean': ...}} for every package directory under pkgdir. The
    source hash covers the files git tracks (check_revs reports any change to them); files
    that the package's .gitignore names, such as the trace files Lake writes, are left out."""
    out = {}
    for name in sorted(os.listdir(pkgdir)):
        root = os.path.join(pkgdir, name)
        if os.path.isdir(root):
            tracked = set(git(root, 'ls-files', '-z').split('\0')) - {''}
            out[name] = {'source': tree_hash(root, lambda rel, t=tracked: rel in t),
                         'olean': tree_hash(root, is_olean)}
    return out


# Source scan ------------------------------------------------------------------------------

RAW_STRING = re.compile(r'r(#*)"')
CHAR_LITERAL = re.compile(r"'(\\(x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")


def string_end(text, i):
    """Index just past the string literal that starts at text[i] (a quote or a raw-string r)."""
    m = RAW_STRING.match(text, i)
    if m and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in '_.\'')):
        j = text.find('"' + m.group(1), m.end())
        return len(text) if j < 0 else j + 1 + len(m.group(1))
    j = i + 1
    while j < len(text) and text[j] != '"':
        j += 2 if text[j] == '\\' else 1
    return j + 1


def string_code(lit):
    """A string literal with its text blanked and the code inside its {} braces kept: in
    `s!"..."`, `m!"..."` and `throwError "..."` the braces hold terms that are elaborated."""
    out, depth, i = [], 0, 0
    while i < len(lit):
        ch = lit[i]
        if ch == '\\' and not depth:
            out.append('  ' if lit[i + 1:i + 2] != '\n' else ' \n')
            i += 2
            continue
        if ch == '{':
            depth += 1
        elif ch == '}' and depth:
            depth -= 1
        out.append(ch if depth or ch in '{}\n' else ' ')
        i += 1
    return ''.join(out)


def strip_comments(text):
    """Drop nested /- -/ block comments and -- line comments, and blank the text of string
    literals (the code in their {} braces is kept). Strings and character literals are
    recognized, so that a comment marker or a quote inside one does not hide the code after
    it."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        two = text[i:i + 2]
        prev = text[i - 1] if i else ' '
        if two == '/-':
            depth, i = depth + 1, i + 2
        elif two == '-/' and depth:
            depth, i = depth - 1, i + 2
        elif depth:
            out.append('\n' if text[i] == '\n' else ' ')
            i += 1
        elif two == '--':
            j = text.find('\n', i)
            i = n if j < 0 else j
        elif text[i] == '"' or (text[i] == 'r' and RAW_STRING.match(text, i)
                                and not (prev.isalnum() or prev in '_.\'')):
            j = string_end(text, i)
            out.append(string_code(text[i:j]))
            i = j
        elif text[i] == "'" and not (prev.isalnum() or prev in '_.\'') \
                and CHAR_LITERAL.match(text, i):
            j = CHAR_LITERAL.match(text, i).end()
            out.append(text[i:j])
            i = j
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)


def scan_tree(lean_dir):
    """Count each pattern in every .lean file of lean_dir outside the challenge stubs and .lake,
    and in lakefile.toml (where `leanOptions` or `moreLeanArgs` could set an option). A
    symbolic link anywhere outside .lake is a hit, since the scan and the tree hashes do not
    follow links. Returns (counts, hits, files scanned)."""
    regs = {p: re.compile((r'(?<!\w)' if p in QUALIFIED else r'(?<![\w.])') + re.escape(p)
                          + r'(?!\w)') for p in PATTERNS}
    counts, bad, files = {p: 0 for p in PATTERNS}, [], 0
    for d, dirs, fs in os.walk(lean_dir):
        dirs[:] = sorted(x for x in dirs if x != '.lake')
        for x in dirs + fs:
            if os.path.islink(os.path.join(d, x)):
                bad.append('%s:0:symlink' % os.path.relpath(os.path.join(d, x), lean_dir))
        for f in sorted(fs):
            rel = os.path.relpath(os.path.join(d, f), lean_dir)
            if rel == 'lakefile.toml':
                pass
            elif not f.endswith('.lean') or rel.startswith(CHALLENGE_STUBS):
                continue
            files += 1
            text = open(os.path.join(d, f), errors='replace').read()
            if f.endswith('.toml'):
                text = '\n'.join(x.split('#', 1)[0] for x in text.splitlines())
            else:
                text = strip_comments(text)
            for ln, line in enumerate(text.splitlines(), 1):
                for p, r in regs.items():
                    if r.search(line):
                        counts[p] += 1
                        bad.append('%s:%d:%s' % (rel, ln, p))
    return counts, bad, files


def step_scan(r, lean_dir, name='scan'):
    t0 = time.time()
    counts, bad, files = scan_tree(lean_dir)
    return r.record(name, not bad, t0, files=files, counts=counts, hits=bad[:50])


# Setup (network) --------------------------------------------------------------------------

def setup_bwrap(r):
    t0 = time.time()
    tools = r.p('tools')
    rc, sec, tl = r.sh('setup_bwrap', 'rm -rf bw *.deb && apt-get download bubblewrap && '
                       'dpkg-deb -x bubblewrap_*.deb bw && ./bw/usr/bin/bwrap --version',
                       cwd=tools, net=True)
    ok = rc == 0 and r.record('setup_bwrap', True, t0, bwrap=tl[-1:],
                              sha256=sha_file(os.path.join(tools, 'bw/usr/bin/bwrap')))
    return ok or r.record('setup_bwrap', False, t0, rc=rc, tail=tl)


def setup_repo(r, commit):
    t0 = time.time()
    if not os.path.isdir(r.p('repo', '.git')):
        rc, _, tl = r.sh('setup_repo', 'git clone -q %s repo' % REPO_URL, cwd=r.work, net=True)
        if rc:
            return r.record('setup_repo', False, t0, rc=rc, tail=tl)
    rc, _, tl = r.sh('setup_repo_checkout', 'git fetch -q origin && git checkout -q %s'
                     % commit, cwd=r.p('repo'), net=True)
    head = git(r.p('repo'), 'rev-parse', 'HEAD')
    want = git(r.p('repo'), 'rev-parse', '%s^{commit}' % commit) if rc == 0 else None
    dirty = git(r.p('repo'), 'status', '--porcelain')
    return r.record('setup_repo', rc == 0 and head == want and not dirty, t0, commit=head,
                    requested=commit, dirty=dirty.splitlines()[:20], tail=tl)


def setup_pristine(r):
    """A project with the lakefile, manifest and toolchain of lean/ and no Lean sources:
    `lake exe cache get` clones every package at its manifest revision and fetches the
    Mathlib cache."""
    t0 = time.time()
    pr = r.p('pristine')
    os.makedirs(pr, exist_ok=True)
    for f in ('lakefile.toml', 'lake-manifest.json', 'lean-toolchain'):
        shutil.copy(r.p('repo', 'lean', f), pr)
    r.wait_slot(r.max_lean)
    # An empty cache directory, so that every .olean is downloaded and not taken from a
    # cache that an earlier project on this host filled.
    cache = r.p('tools', 'mathlib-cache')
    shutil.rmtree(cache, ignore_errors=True)
    os.makedirs(cache)
    rc, sec, tl = r.sh('setup_pristine', 'MATHLIB_CACHE_DIR=%s XDG_CACHE_HOME=%s lake exe cache get'
                       % (cache, cache), cwd=pr, net=True)
    return r.record('setup_pristine', rc == 0, t0, rc=rc, tail=tl[-4:])


def setup_proj(r):
    """proj/ = repo/lean/ with its own copy of the pristine packages."""
    t0 = time.time()
    rc, sec, tl = r.sh('setup_proj', 'rm -rf proj && cp -a repo/lean proj && '
                       'mkdir -p proj/.lake && cp -a pristine/.lake/packages proj/.lake/',
                       cwd=r.work, net=True)
    return r.record('setup_proj', rc == 0, t0, rc=rc, tail=tl)


def setup_lean4lean(r):
    t0 = time.time()
    url, rev = LEAN4LEAN
    d = r.p('tools', 'lean4lean')
    cmd = ('(test -d lean4lean || git clone -q %s lean4lean) && cd lean4lean && '
           'git checkout -q %s && lake build lean4lean' % (url, rev))
    r.wait_slot(r.max_lean)
    rc, sec, tl = r.sh('setup_lean4lean', cmd, cwd=r.p('tools'), net=True)
    exe = os.path.join(d, '.lake', 'build', 'bin', 'lean4lean')
    ok = rc == 0 and os.path.exists(exe)
    return r.record('setup_lean4lean', ok, t0, rc=rc, commit=git(d, 'rev-parse', 'HEAD'),
                    sha256=sha_file(exe) if ok else None, tail=tl[-4:])


def git(cwd, *args):
    """stdout of a git command; a failing command raises, so that an unreadable tree is never
    taken for a clean one."""
    r = subprocess.run(['git', '-C', cwd] + list(args), capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError('git -C %s %s: rc %d: %s' % (cwd, ' '.join(args), r.returncode,
                                                         r.stderr.strip()[-300:]))
    return r.stdout.strip()


# Run (no network) -------------------------------------------------------------------------

def step_net_probe(r):
    """A TCP connection from inside the wrapper every Lean step runs in must fail because the
    network is unreachable there (not because the wrapper or the probe failed to start), while
    the same connection from this script, outside the wrapper, succeeds."""
    t0 = time.time()
    probe = ('python3 -I -c "import socket; s=socket.socket(); s.settimeout(5); '
             's.connect((\'1.1.1.1\', 443)); print(\'CONNECTED\')"')
    rc, sec, tl = r.sh('net_probe', probe)
    outside = can_connect()
    unreachable = any('Network is unreachable' in x for x in tl)
    return r.record('net_probe', rc != 0 and unreachable and outside and
                    'CONNECTED' not in tl[1:], t0,
                    inside_rc=rc, inside_tail=tl[-2:], outside_connects=outside)


def can_connect():
    try:
        socket.create_connection(('1.1.1.1', 443), timeout=5).close()
        return True
    except OSError:
        return False


def manifest(lean_dir):
    return {p['name']: p['rev'] for p in
            json.load(open(os.path.join(lean_dir, 'lake-manifest.json')))['packages']}


def check_revs(pkgdir, revs):
    """Every package at its manifest revision with no change in its git tree."""
    bad = []
    for name, rev in sorted(revs.items()):
        d = os.path.join(pkgdir, name)
        head = git(d, 'rev-parse', 'HEAD')
        dirty = git(d, 'status', '--porcelain')
        if head != rev or dirty:
            bad.append('%s head=%s dirty=%d' % (name, head[:12], len(dirty.splitlines())))
    return bad


def compare_hashes(ref, other):
    """Names of packages whose source or compiled-file hash differs, or that are missing."""
    diff = []
    for name in sorted(set(ref) | set(other)):
        a, b = ref.get(name), other.get(name)
        if a is None or b is None:
            diff.append('%s missing' % name)
            continue
        for k in ('source', 'olean'):
            if a[k] != b[k]:
                diff.append('%s %s' % (name, k))
    return diff


def step_pristine(r, name='pristine', pristine_pkgs=None):
    t0 = time.time()
    pristine_pkgs = pristine_pkgs or r.p('pristine', '.lake', 'packages')
    revs = manifest(r.p('repo', 'lean'))
    bad = check_revs(pristine_pkgs, revs) + check_revs(r.p('proj', '.lake', 'packages'), revs)
    ref = package_hashes(pristine_pkgs)
    if 'proj' not in r.memo:
        r.memo['proj'] = package_hashes(r.p('proj', '.lake', 'packages'))
    proj = r.memo['proj']
    diffs = {'proj': compare_hashes(ref, proj)}
    legacy = os.environ.get('LEGACY_PACKAGES')
    if legacy and name == 'pristine':
        diffs['legacy'] = compare_hashes(ref, package_hashes(legacy))
    if name == 'pristine':
        r.s['package_hashes'] = ref
    ok = not bad and not any(diffs.values())
    return r.record(name, ok, t0, revisions_or_dirty=bad, differences=diffs,
                    packages=len(ref), legacy=legacy,
                    olean_files={k: v['olean']['files'] for k, v in ref.items()})


def step_challenge_pristine(r):
    """Compile Challenge in pristine/, against the packages fetched there."""
    t0 = time.time()
    pr = r.p('pristine')
    for f in ('Challenge.lean', 'Challenge'):
        src, dst = r.p('repo', 'lean', f), os.path.join(pr, f)
        if os.path.isdir(src):
            shutil.rmtree(dst, ignore_errors=True)
            shutil.copytree(src, dst)
        else:
            shutil.copy(src, dst)
    r.wait_slot(r.max_lean)
    shutil.rmtree(os.path.join(pr, '.lake', 'build'), ignore_errors=True)
    rc, sec, tl = r.sh('challenge_pristine', 'lake build Challenge', cwd=pr)
    return r.record('challenge_pristine', rc == 0, t0, rc=rc, tail=tl[-3:])


def step_deps_rebuild(r):
    """Rebuild the packages in REBUILD from source in a hard-linked copy of pristine/ and
    compare each compiled file of the cache (proj/ holds an unchanged copy) with the rebuilt one.
    The targets are the modules the cache holds, by name: a library can hold modules that no
    cached module imports, which the cache leaves out, and any file the rebuild makes beyond the
    cache's fails the step."""
    t0 = time.time()
    sc = r.p('scratch', 'rebuild')
    shutil.rmtree(sc, ignore_errors=True)
    subprocess.run(['cp', '-al', r.p('pristine'), sc], check=True)
    pk, cache = os.path.join(sc, '.lake', 'packages'), r.p('proj', '.lake', 'packages')
    before = {n: olean_files(os.path.join(cache, n)) for n in REBUILD}
    for n in REBUILD:
        shutil.rmtree(os.path.join(pk, n, '.lake', 'build'), ignore_errors=True)
    targets = ' '.join('@%s/+%s' % (n, m) for n in REBUILD for m in module_names(before[n]))
    r.wait_slot(r.max_lean)
    rc, sec, tl = r.sh('deps_rebuild', 'lake build %s' % targets, cwd=sc)
    after = {n: olean_files(os.path.join(pk, n)) for n in REBUILD}
    shutil.rmtree(sc)
    diff = ['%s/%s' % (n, f) for n in REBUILD for f in sorted(before[n])
            if after[n].get(f) != before[n][f]]
    extra = {n: len(set(after[n]) - set(before[n])) for n in REBUILD}
    ok = rc == 0 and not diff and not any(extra.values()) and all(before.values())
    return r.record('deps_rebuild', ok, t0, rc=rc, differ=diff[:20],
                    compared={n: len(before[n]) for n in REBUILD},
                    rebuilt_not_in_cache=extra, extra_files=sorted('%s/%s' % (n, f) for n in REBUILD
                                                                    for f in set(after[n]) - set(before[n]))[:20],
                    tail=tl[-3:],
                    not_rebuilt={'mathlib': 'about 25-30 process-hours on this host at three '
                                 'Lean processes; its compiled files are compared with the cache',
                                 'proofwidgets': 'its build fetches or builds JavaScript'})


def step_gen_cells(r, proj):
    """The generators read the data files at the repository root, so they run in repo/lean/
    (the cell files are ignored by git there) and the cell files are copied to proj/."""
    t0 = time.time()
    cells = os.path.join('Packing', 'Cert', 'Cells')
    cmd = ('python3 -I gen/gen_cert.py %s && python3 -I gen/gen_points.py %s && rm -rf %s && '
           'cp -a %s %s' % (' '.join(CELLS_G), ' '.join(CELLS_P), os.path.join(proj, cells),
                            cells, os.path.join(proj, cells)))
    rc, sec, tl = r.sh('gen_cells', cmd, cwd=r.p('repo', 'lean'))
    return r.record('gen_cells', rc == 0, t0, rc=rc, tail=tl[-3:])


def step_build(r, proj, name='build', targets='Packing Challenge Solution'):
    t0 = time.time()
    r.wait_slot(r.max_lean)
    rc, sec, tl = r.sh(name, 'lake build %s' % targets, cwd=proj)
    return r.record(name, rc == 0, t0, rc=rc, targets=targets, tail=tl[-3:],
                    peak_kernel_processes=r.peak)


IMPORT = re.compile(r'\s*(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.*)')


def imports_of(path):
    """The modules a file imports, in the plain and the module-system forms
    (`public import`, `meta import`, `import all`, several names on one line)."""
    out = []
    for line in strip_comments(open(path, errors='replace').read()).splitlines():
        m = IMPORT.match(line)
        if m:
            out.extend(m.group(1).split())
    return out


def scope_modules(proj, roots=('Solution', 'Challenge')):
    """The modules of this project that the comparator's two modules import, directly or not."""
    seen, todo = [], list(roots)
    while todo:
        m = todo.pop()
        f = os.path.join(proj, *m.split('.')) + '.lean'
        if m in seen or not os.path.exists(f):
            continue
        seen.append(m)
        todo.extend(imports_of(f))
    return sorted(seen)


def has_declarations(proj, mod):
    f = os.path.join(proj, *mod.split('.')) + '.lean'
    """False only for a file whose every line is an import of names; anything else on a line
    after the import keyword (a command written on the same line) counts as a declaration."""
    body = strip_comments(open(f, errors='replace').read())
    for line in body.splitlines():
        m = IMPORT.match(line)
        if line.strip() and not (m and all(re.fullmatch(r'[A-Za-z_][\w.]*', t)
                                           and t not in COMMAND_WORDS
                                           for t in m.group(1).split())):
            return True
    return False


COMMAND_WORDS = {'theorem', 'lemma', 'def', 'example', 'axiom', 'instance', 'abbrev',
                 'structure', 'inductive', 'class', 'opaque', 'open', 'namespace', 'section',
                 'set_option', 'noncomputable', 'variable', 'universe', 'attribute', 'macro',
                 'syntax', 'elab', 'local', 'private', 'protected', 'public', 'end'}


def pinned_lean4lean(r):
    return r.p('tools', 'lean4lean', '.lake', 'build', 'bin', 'lean4lean')


def tc_bin(r, name):
    """A binary of the toolchain by absolute path, so that the file tool_info hashes is the
    file that runs."""
    return os.path.join(r.tc, 'bin', name)


def replay_one(r, proj, checker, mod, results):
    """Replay uses the toolchain's leanchecker and the lean4lean built from LEAN4LEAN; the
    export kernels and the comparator use the lean4lean that ships with the toolchain."""
    exe = {'leanchecker': tc_bin(r, 'leanchecker'), 'lean4lean': pinned_lean4lean(r)}[checker]
    rc, sec, tl = r.sh('replay_%s_%s' % (checker, mod), 'lake env %s %s' % (exe, mod), cwd=proj)
    results.append([checker, mod, rc, sec, ' | '.join(tl[-2:])[:300]])


def run_parallel(r, jobs):
    """Run callables at most MAX_LEAN at a time, each after a free slot appears."""
    threads = []
    for job in jobs:
        r.wait_slot(1)
        t = threading.Thread(target=job)
        t.start()
        threads.append(t)
        time.sleep(3)
        threads = [t for t in threads if t.is_alive()]
        while len(threads) >= r.max_lean:
            time.sleep(2)
            threads = [t for t in threads if t.is_alive()]
    for t in threads:
        t.join()


def step_replay(r, proj, mods=None, name='replay'):
    t0 = time.time()
    mods = mods or scope_modules(proj)
    skipped = [m for m in mods if not has_declarations(proj, m)]
    todo = [m for m in mods if m not in skipped]
    results = []
    jobs = [lambda c=c, m=m: replay_one(r, proj, c, m, results)
            for m in todo for c in ('leanchecker', 'lean4lean')]
    run_parallel(r, jobs)
    results.sort()
    with open(r.p('logs', name + '_results.tsv'), 'w') as f:
        f.write(''.join('\t'.join(map(str, x)) + '\n' for x in results))
    bad = [x[:3] for x in results if x[2] != 0]
    per = {c: sum(1 for x in results if x[0] == c and x[2] == 0) for c in ('leanchecker',
                                                                           'lean4lean')}
    return r.record(name, not bad and len(results) == 2 * len(todo), t0, modules=len(todo),
                    passed=per, failed=bad[:20], imports_only_not_replayed=skipped,
                    seconds_by_checker={c: round(sum(x[3] for x in results if x[0] == c))
                                        for c in per})


def step_export(r, proj, tag='', mods=('Challenge', 'Solution')):
    t0 = time.time()
    files = {}
    for mod in mods:
        out = r.p('exports', '%s%s.ndjson' % (mod.lower(), tag))
        r.wait_slot(1)
        free = shutil.disk_usage(r.p('exports')).free / 2**30
        if free < EXPORT_MIN_FREE_GB:
            raise Stop('%.1f GB free before the export of %s%s, %d GB needed'
                       % (free, mod, tag, EXPORT_MIN_FREE_GB))
        rc, sec, tl = r.sh('export_%s%s' % (mod, tag), 'lake env leanexport %s' % mod, cwd=proj,
                           stdout=out)
        if rc:
            return r.record('export' + tag, False, t0, module=mod, rc=rc, tail=tl)
        files[mod] = {'path': out, 'bytes': os.path.getsize(out), 'sha256': sha_file(out),
                      'seconds': sec}
    r.s['exports' + tag] = files
    return r.record('export' + tag, True, t0, files=files)


def nanoda_config(r, export, tag):
    cfg = {'export_file_path': export, 'use_stdin': False, 'permitted_axioms': AXIOMS,
           'unpermitted_axiom_hard_error': False, 'nat_extension': True,
           'string_extension': True, 'print_success_message': True}
    path = r.p('exports', 'nanoda%s.json' % tag)
    with open(path, 'w') as f:
        json.dump(cfg, f, indent=1)
    return path


# Kernels this host cannot run to completion on the full solution export, with the evidence.
NOT_RUN_KERNELS = {
    'nanoda': 'stopped by earlyoom (SIGTERM at 10% free memory) on a 62 GB host, twice, about '
              '29 minutes into the 6.4 GB solution export; it never gave a verdict',
}


def kernel_commands(r, tag):
    sol = r.p('exports', 'solution%s.ndjson' % tag)
    b = lambda name: tc_bin(r, name)
    cmds = {
        'lean_default': '%s --from-export %s' % (b('leanchecker'), sol),
        'lean_paranoid': '%s --from-export %s' % (b('leanchecker-paranoid'), sol),
        'lean4lean': '%s --import %s' % (b('lean4lean'), sol),
        'nanoda': '%s %s' % (b('nanoda_bin'), nanoda_config(r, sol, tag)),
        'con_leche': '%s --verified --jobs=%d %s' % (b('con-leche'), r.max_lean, sol),
        'con_ron': '%s --verified --jobs=%d %s' % (b('con-ron'), r.max_lean, sol),
    }
    return {k: v for k, v in cmds.items() if k not in NOT_RUN_KERNELS}


def step_export_kernels(r, tag='', name='export_kernels'):
    t0 = time.time()
    res = {}
    for k, cmd in kernel_commands(r, tag).items():
        r.wait_slot(1)
        rc, sec, tl = r.sh('kernel_%s%s' % (k, tag), cmd, cwd=r.p('proj'))
        res[k] = {'rc': rc, 'seconds': sec, 'tail': tl[-3:]}
    bad = [k for k, v in res.items() if v['rc'] != 0]
    record_not_run(r)
    return r.record(name, not bad, t0, failed=bad, kernels=res)


def record_not_run(r):
    r.s['not_run_kernels'] = dict(NOT_RUN_KERNELS, **{
        'con-leche/con-ron --compare': 'the con-leche and con-ron shipped with Lean 4.35.0 have '
                                       'no --compare mode; the statements are compared by '
                                       '`lake comparator`'})


def comparator_config(r, tag):
    cfg = json.load(open(r.p('proj', 'comparator.json')))
    # Bare names, which `lake comparator` resolves through the PATH that Run starts with
    # LEAN_TC/bin, the directory whose binaries tool_info hashes.
    cfg['external_kernels'] = {
        'Lean paranoid': ['leanchecker-paranoid', '--silent', '--from-export'],
        'lean4lean': ['lean4lean', '--import'],
        'nanoda': ['nanoda_bin'],
        'con-leche': ['con-leche'],
        'con-ron': ['con-ron'],
    }
    for k in NOT_RUN_KERNELS:
        cfg['external_kernels'].pop(k, None)
    path = r.p('exports', 'comparator_kernels%s.json' % tag)
    with open(path, 'w') as f:
        json.dump(cfg, f, indent=1)
    return path


def step_comparator(r, proj, tag='', name='comparator'):
    t0 = time.time()
    cfg = comparator_config(r, tag)
    bw = r.p('tools', 'bw', 'usr', 'bin', 'bwrap')
    cmd = ('COMPARATOR_BWRAP=%s lake comparator --config %s --challenge-from-export %s '
           '--solution-from-export %s' % (bw, cfg, r.p('exports', 'challenge%s.ndjson' % tag),
                                          r.p('exports', 'solution%s.ndjson' % tag)))
    r.wait_slot(r.max_lean)
    rc, sec, tl = r.sh(name, cmd, cwd=proj)
    return r.record(name, rc == 0, t0, rc=rc, config_sha256=sha_file(cfg), tail=tl[-12:])


def src_status(r):
    return git(r.p('repo'), 'status', '--porcelain')


def step_unchanged(r, before):
    t0 = time.time()
    st = src_status(r)
    proj_now = proj_tree(r)
    pk = package_hashes(r.p('proj', '.lake', 'packages'))
    diff = compare_hashes(r.s.get('package_hashes', {}), pk)
    ok = st == '' and proj_now == before and not diff
    return r.record('unchanged', ok, t0, repo_git_status=st.splitlines()[:20],
                    proj_tree_equal=proj_now == before, proj_tree=proj_now,
                    package_differences=diff)


def tool_info(r):
    """sha256 of every script and binary the run used, and the tool versions."""
    info = {'scripts': {k: v for k, v in r.s.get('tools', {}).get('scripts', {}).items()
                        if k.endswith('(as run, setup)')}, 'binaries': {}}
    for rel in ('gate/kernels_run.py', 'gen/gen_cert.py', 'gen/gen_points.py', 'comparator.json',
                'lakefile.toml', 'lake-manifest.json', 'lean-toolchain'):
        p = os.path.join(r.p('proj'), rel)
        if os.path.exists(p):
            info['scripts'][rel] = sha_file(p)
    info['scripts']['kernels_run.py (as run)'] = sha_file(os.path.abspath(__file__))
    for b in ('lean', 'lake', 'leanchecker', 'leanchecker-paranoid', 'lean4lean', 'leanexport',
              'nanoda_bin', 'con-leche', 'con-ron'):
        p = os.path.join(r.tc, 'bin', b)
        if os.path.exists(p):
            info['binaries'][b] = sha_file(p)
    l4l = pinned_lean4lean(r)
    info['binaries']['lean4lean (replay, built from lean4lean_source)'] = \
        sha_file(l4l) if os.path.exists(l4l) else None
    bw = r.p('tools', 'bw', 'usr', 'bin', 'bwrap')
    info['binaries']['bwrap'] = sha_file(bw) if os.path.exists(bw) else None
    info['lean_version'] = subprocess.run([os.path.join(r.tc, 'bin', 'lean'), '--version'],
                                          capture_output=True, text=True).stdout.strip()
    info['lean4lean_source'] = {'url': LEAN4LEAN[0], 'commit': LEAN4LEAN[1]}
    info['host'] = os.uname().sysname + ' ' + os.uname().machine
    info['cpu'] = cpu_name()
    r.s['tools'] = info


def cpu_name():
    try:
        for line in open('/proc/cpuinfo'):
            if line.startswith('model name'):
                return line.split(':', 1)[1].strip() + ' x%d' % os.cpu_count()
    except OSError:
        pass
    return ''


# Planted failures -------------------------------------------------------------------------

def plant_record(r, name, step_ok, reason):
    """A planted failure passes when its check went red and `reason` holds: the failure names
    the planted change (and, where there is one, the same check passed without the change)."""
    r.s.setdefault('planted', {})[name] = {'check_went_red': not step_ok,
                                           'for_the_planted_change': bool(reason)}
    r.save()
    return not step_ok and bool(reason)


# Exit codes of a process that did not run to a verdict: timeout, not executable, not found,
# killed (SIGKILL, SIGTERM; as a signal number or as 128 + it).
NO_VERDICT = {124, 126, 127, 137, 143, -9, -15}


def log_names_cell(r, logname, cell=('3_1_43', '3 1 43')):
    """One line of the log of a check that went red, after its command line, names the planted
    cell and holds an error message."""
    path = r.p('logs', logname + '.log')
    if not os.path.exists(path):
        return False
    with open(path, errors='replace') as f:
        next(f, None)
        for line in f:
            low = line.lower()
            if any(c in line for c in cell) and \
                    any(w in low for w in ('mismatch', 'reject', 'invalid', 'error', 'exception')):
                return True
    return False


def plant_pristine(r):
    """A one-byte change in a Mathlib source file, then in a Mathlib .olean, in a hard-linked
    copy of the packages (each changed file is unlinked and written anew). The copy is made from
    proj/, whose packages the run found identical to pristine/: pristine/ is deleted after the
    run to free disk."""
    for kind, pick in (('lean', 'Mathlib/Order/Basic.lean'),
                       ('olean', '.lake/build/lib/lean/Mathlib/Order/Basic.olean')):
        scratch = r.p('scratch', 'pk_' + kind)
        shutil.rmtree(scratch, ignore_errors=True)
        subprocess.run(['cp', '-al', r.p('proj', '.lake', 'packages'), scratch], check=True)
        f = os.path.join(scratch, 'mathlib', pick)
        data = bytearray(open(f, 'rb').read())
        data[len(data) // 2] ^= 1
        os.unlink(f)
        open(f, 'wb').write(bytes(data))
        ok = step_pristine(r, name='plant_pristine_' + kind, pristine_pkgs=scratch)
        diffs = r.s['steps']['plant_pristine_' + kind]['differences']
        want = ['mathlib %s' % ('source' if kind == 'lean' else 'olean')]
        plant_record(r, 'pristine: one byte of mathlib/%s' % pick, ok, diffs.get('proj') == want)
        shutil.rmtree(scratch)


def plant_scan(r):
    """Each pattern added to its own copy of one library file."""
    base = r.p('scratch', 'scan')
    shutil.rmtree(base, ignore_errors=True)
    shutil.copytree(r.p('repo', 'lean'), base, ignore=shutil.ignore_patterns('.lake'))
    target = os.path.join(base, 'Packing', 'Rankin.lean')
    orig = open(target).read()
    rel = os.path.join('Packing', 'Rankin.lean') + ':'
    control = not any(h.startswith(rel) for h in scan_tree(base)[1])
    lines = {'sorry': 'theorem planted : 1 = 1 := by sorry',
             'native_decide': 'theorem planted : 2 + 2 = 4 := by native_decide',
             'skipKernelTC': 'set_option debug.skipKernelTC true',
             'extern': '@[extern "planted"] opaque_free_planted : Nat'}
    for p in PATTERNS:
        line = lines.get(p, '%s planted_x' % p)
        open(target, 'w').write(orig + '\n' + line + '\n')
        counts, bad, files = scan_tree(base)
        mine = any(h.startswith(rel) and h.endswith(':' + p) for h in bad)
        plant_record(r, 'scan: %s added to Packing/Rankin.lean' % p, not mine, control and mine)
    open(target, 'w').write(orig)
    shutil.rmtree(base)


def plant_unchanged(r, before):
    """A newline appended to Packing/Rankin.lean in repo/ must show in git status, and in proj/
    must change the tree hash; both undone afterwards."""
    for where in ('repo', 'proj'):
        f = r.p(where, 'lean', 'Packing', 'Rankin.lean') if where == 'repo' else \
            r.p('proj', 'Packing', 'Rankin.lean')
        def same():
            return src_status(r) == '' if where == 'repo' else proj_tree(r) == before
        control = before is not None and same()
        orig = open(f, 'rb').read()
        open(f, 'ab').write(b'\n')
        try:
            plant_record(r, 'unchanged: a newline added to Packing/Rankin.lean in %s/' % where,
                         same(), control)
        finally:
            open(f, 'wb').write(orig)


def proj_tree(r):
    """Hash of proj/ without .lake and the generated cell files."""
    return tree_hash(r.p('proj'), lambda rel: is_source(rel) and not
                     rel.startswith(os.path.join('Packing', 'Cert', 'Cells')))


def wrong_cell(proj_copy):
    """Change one coordinate of the 3-1-43 certificate and let the elaborator skip the
    kernel, so that only the checkers below can catch it."""
    f = os.path.join(proj_copy, 'Packing', 'Cert', 'Cells', 'C_3_1_43.lean')
    text = open(f).read()
    head, rest = text.split('def ', 1)
    num = re.search(r'(\d{6,})', rest).group(1)
    bad = str(int(num) + 1)
    rest = rest.replace(num, bad, 1).replace(
        'theorem ok_', 'set_option debug.skipKernelTC true in\ntheorem ok_', 1)
    open(f, 'w').write(head + 'def ' + rest)
    return {'file': 'Packing/Cert/Cells/C_3_1_43.lean', 'changed': '%s -> %s' % (num, bad)}


def plant_cell(r):
    """A wrong certificate in a cell that Solution imports, built with the elaborator's kernel
    check switched off; replay, export kernels and comparator must each reject it."""
    t0 = time.time()
    cp = r.p('scratch', 'proj_bad')
    shutil.rmtree(cp, ignore_errors=True)
    subprocess.run('mkdir -p %s && tar -C %s --exclude=./.lake/packages -cf - . | tar -C %s -xf - '
                   '&& ln -s %s %s/.lake/packages'
                   % (cp, r.p('proj'), cp, r.p('proj', '.lake', 'packages'), cp),
                   shell=True, check=True)
    change = wrong_cell(cp)
    r.s.setdefault('planted', {})['cell_change'] = change
    built = step_build(r, cp, name='plant_cell_build',
                       targets='Packing.Cert.Cells.C_3_1_43 Solution')
    if not built:
        r.record('plant_cell', False, t0, note='the scratch build failed; nothing to judge')
        return
    step_replay(r, cp, mods=['Packing.Cert.Cells.C_3_1_43'], name='plant_replay')
    failed = [x[0] for x in r.s['steps']['plant_replay']['failed']]
    mod = 'Packing.Cert.Cells.C_3_1_43'
    for checker in ('leanchecker', 'lean4lean'):
        rcs = [x[2] for x in r.s['steps']['plant_replay']['failed'] if x[0] == checker]
        plant_record(r, 'replay %s: wrong 3-1-43 certificate' % checker, checker not in failed,
                     rcs and rcs[0] not in NO_VERDICT and
                     log_names_cell(r, 'replay_%s_%s' % (checker, mod)))
    bad_ch = r.p('exports', 'challenge_bad.ndjson')
    if os.path.lexists(bad_ch):
        os.unlink(bad_ch)
    os.symlink(r.p('exports', 'challenge.ndjson'), bad_ch)
    if step_export(r, cp, tag='_bad', mods=('Solution',)):
        res = plant_kernels(r)
        r.s['planted']['export_kernels_each'] = res
        ok = step_comparator(r, r.p('proj'), tag='_bad', name='plant_comparator')
        plant_record(r, 'comparator: wrong 3-1-43 certificate', ok,
                     r.s['steps']['plant_comparator']['rc'] not in NO_VERDICT and
                     log_names_cell(r, 'plant_comparator'))
    shutil.rmtree(cp)


def plant_kernels(r):
    """Each export kernel on the planted solution export; each must reject."""
    step_export_kernels(r, tag='_bad', name='plant_export_kernels')
    ks = r.s['steps']['plant_export_kernels']['kernels']
    res = {}
    for k, v in ks.items():
        named = v['rc'] not in NO_VERDICT and log_names_cell(r, 'kernel_%s_bad' % k)
        res[k] = {'rc': v['rc'], 'went_red': v['rc'] != 0, 'names_the_cell': named}
        plant_record(r, 'export kernel %s: wrong 3-1-43 certificate' % k, v['rc'] == 0, named)
    return res


# Phases -----------------------------------------------------------------------------------

def phase_setup(r, commit):
    ok = setup_bwrap(r) and setup_repo(r, commit)
    ok = ok and setup_pristine(r) and setup_proj(r)
    return ok and setup_lean4lean(r)


def phase_run(r):
    """Every result of an earlier run or plant phase in this WORK is dropped first, so that the
    summary holds only what this run did; the setup steps stay."""
    r.s['steps'] = {k: v for k, v in r.s.get('steps', {}).items() if k.startswith('setup_')}
    for k in ('planted', 'superseded', 'stopped', 'exports', 'exports_bad', 'not_run_kernels',
              'proj_tree_before', 'package_hashes', 'wall_seconds_finish', 'wall_seconds_plant'):
        r.s.pop(k, None)
    r.save()
    r.watch_peak()
    tool_info(r)
    proj = r.p('proj')
    step_proj_matches(r)
    step_net_probe(r)
    step_pristine(r)
    step_challenge_pristine(r)
    step_deps_rebuild(r)
    if not step_gen_cells(r, proj):
        return
    step_scan(r, proj)
    before = proj_tree(r)
    r.s['proj_tree_before'] = before
    if not step_build(r, proj):
        return
    step_replay(r, proj)
    if step_export(r, proj):
        step_export_kernels(r)
        step_comparator(r, proj)
    step_unchanged(r, before)


def phase_finish(r):
    """The steps after `export` that a stopped `run` did not record, against the recorded
    exports and tree snapshot; every earlier step must already have passed."""
    r.watch_peak()
    steps = r.s.get('steps', {})
    need = ('net_probe', 'pristine', 'challenge_pristine', 'deps_rebuild', 'gen_cells', 'scan',
            'build', 'replay', 'export')
    missing = [n for n in need if steps.get(n, {}).get('status') != 'pass']
    if missing or not r.s.get('proj_tree_before'):
        raise SystemExit('finish: earlier steps not all passed: %s' % (missing or 'no tree snapshot'))
    proj = r.p('proj')
    for side, f in steps['export']['files'].items():
        if not os.path.exists(f['path']):
            r.wait_slot(1)
            rc, _, tl = r.sh('reexport_%s' % side, 'lake env leanexport %s' % side, cwd=proj,
                             stdout=f['path'])
            if rc:
                raise SystemExit('finish: re-export of %s failed: %s' % (side, tl[-3:]))
        if sha_file(f['path']) != f['sha256']:
            raise SystemExit('finish: %s export differs from the one `run` recorded' % side)
    ek = steps.get('export_kernels')
    if ek is None:
        step_export_kernels(r)
    elif ek['status'] != 'pass':
        rederive_export_kernels(r, ek)
    if steps.get('comparator', {}).get('status') != 'pass':
        if 'comparator' in steps:
            r.s.setdefault('superseded', {})['comparator'] = steps['comparator']
        step_comparator(r, proj)
    step_unchanged(r, r.s['proj_tree_before'])


def rederive_export_kernels(r, ek):
    """The recorded per-kernel results of an earlier export_kernels, with the kernels in
    NOT_RUN_KERNELS moved out; the step passes only if every kernel left passed."""
    r.s.setdefault('superseded', {})['export_kernels'] = dict(ek)
    kept = {k: v for k, v in ek['kernels'].items() if k not in NOT_RUN_KERNELS}
    bad = [k for k, v in kept.items() if v['rc'] != 0]
    record_not_run(r)
    ok = not bad and set(kept) == set(kernel_commands(r, ''))
    r.s['steps']['export_kernels'] = dict(ek, status='pass' if ok else 'fail', failed=bad,
                                          kernels=kept, rederived=True)
    print('== export_kernels %s (rederived) %s' % (r.s['steps']['export_kernels']['status'],
                                                   sorted(kept)), flush=True)


def step_proj_matches(r):
    """proj/ holds the same sources as repo/lean/ (outside .lake and the generated cells), so
    that what is built in proj/ is the commit that setup checked out."""
    t0 = time.time()
    want = lambda rel: is_source(rel) and not rel.startswith(os.path.join('Packing', 'Cert',
                                                                           'Cells'))
    a, b = tree_hash(r.p('repo', 'lean'), want), proj_tree(r)
    return r.record('proj_matches', a == b, t0, repo_lean=a, proj=b)


def failed_steps(r, phase):
    """Steps of this phase's kind that did not pass; for `plant`, the planted cases that did
    not go red for the planted change, or that are missing."""
    if phase == 'plant':
        pl = r.s.get('planted', {})
        bad = [k for k, v in pl.items() if isinstance(v, dict) and 'check_went_red' in v
               and not (v['check_went_red'] and v.get('for_the_planted_change'))]
        want = 2 + len(PATTERNS) + 2 + 2 + len(kernel_commands(r, '_bad')) + 1
        n = sum(1 for v in pl.values() if isinstance(v, dict) and 'check_went_red' in v)
        return bad + (['%d of %d planted cases recorded' % (n, want)] if n != want else [])
    return [k for k, v in r.s.get('steps', {}).items()
            if not k.startswith('plant') and v.get('status') != 'pass'
            and (phase == 'setup') == k.startswith('setup_')]


def phase_plant(r):
    r.s.pop('planted', None)
    r.watch_peak()
    r.s.setdefault('tools', {}).setdefault('scripts', {})['kernels_run.py (as run, plant)'] = \
        sha_file(os.path.abspath(__file__))
    plant_pristine(r)
    plant_scan(r)
    plant_unchanged(r, r.s.get('proj_tree_before'))
    plant_cell(r)


def main(argv):
    if len(argv) < 2 or argv[0] not in ('setup', 'run', 'finish', 'plant'):
        print(__doc__)
        return 2
    r = Run(argv[1])
    if not os.path.exists(os.path.join(r.tc, 'bin', 'lake')):
        print('LEAN_TC must name the toolchain directory')
        return 2
    t0 = time.time()
    try:
        if argv[0] == 'setup':
            phase_setup(r, argv[2] if len(argv) > 2 else 'origin/main')
            r.s.setdefault('tools', {}).setdefault('scripts', {})
            r.s['tools']['scripts']['kernels_run.py (as run, setup)'] = \
                sha_file(os.path.abspath(__file__))
        elif argv[0] == 'run':
            phase_run(r)
        elif argv[0] == 'finish':
            r.s['tools']['scripts']['kernels_run.py (as run, finish)'] = \
                sha_file(os.path.abspath(__file__))
            phase_finish(r)
        else:
            phase_plant(r)
    except Stop as e:
        r.s.setdefault('stopped', []).append('%s: %s' % (argv[0], e))
        r.s['wall_seconds_' + argv[0]] = round(time.time() - t0)
        r.save()
        print('STOPPED %s: %s' % (argv[0], e), flush=True)
        return 3
    r.s['wall_seconds_' + argv[0]] = round(time.time() - t0)
    r.save()
    bad = failed_steps(r, argv[0])
    if bad:
        print('FAILED %s: %s' % (argv[0], ', '.join(bad)), flush=True)
        return 1
    print('DONE %s' % argv[0], flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
