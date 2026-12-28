"""Mutation check for the version 1.10 addition to check_all.py (the cci table, circles in the unit circle): each
planted defect must make check_packomania fail, and each genuine cci row must pass.
usage (from the check/ directory): python3 mutate_v110.py   -> last line PASS or FAIL"""
import csv, os, shutil, sys, tempfile
from decimal import Decimal
sys.path.insert(0, os.getcwd())
import check_all as C

TAB = 'packomania-cci'
rows = [r for r in csv.DictReader(open('../cells.csv')) if r['table'] == TAB]
tmp = tempfile.mkdtemp()
results = []


def snap(read, change=None):
    radii = C.radius_table('packomania_cci_radius_%s.txt' % read)
    if change:
        radii = dict(radii)
        radii.update(change)
    return radii, C.suffix_max(radii)


def tables(change=None):
    return lambda tab, read: snap(read, change)


def edit(src, fn):
    lines = open(src).read().splitlines()
    fn(lines)
    dst = os.path.join(tmp, os.path.basename(src))
    open(dst, 'w').write('\n'.join(lines) + '\n')
    return dst


def coord_lines(lines):
    return [i for i, l in enumerate(lines) if i and l.strip() and not l.startswith('#')]


def overlap(lines):
    """put centre 2 on top of centre 1 (distance 0)"""
    k = coord_lines(lines)
    f1, f2 = lines[k[0]].split(), lines[k[1]].split()
    lines[k[1]] = ' '.join([f2[0]] + f1[1:])


def outside(lines):
    """push one centre onto the container wall"""
    k = coord_lines(lines)[-1]
    f = lines[k].split()
    lines[k] = ' '.join([f[0], '0.99999', '0'])


def drop_one(lines):
    del lines[coord_lines(lines)[-1]]


def raise_radius_line(lines):
    lines[0] = str(Decimal(lines[0]) + Decimal('1e-9'))


def run(name, fn):
    try:
        msg, _ = fn()
    except Exception as e:
        msg = ['error %r' % (e,)]
    results.append((name, bool(msg)))
    label = ('clean  ' if not msg else 'FLAGGED ') if name.startswith('control') else ('caught ' if msg else 'MISSED ')
    print(label + name, '|', '; '.join(msg)[:150])


for r in rows:
    run('control: cci N=%s genuine (should NOT be caught)' % r['cell'],
        lambda: C.check_packomania(r, '../' + r['file'], TAB, tables()))
r = rows[0]
N, f, read = int(r['cell']), '../' + r['file'], r['table_read']
over = str(Decimal(r['our_value']) + Decimal('1e-6'))
run('cci: table value for N raised above ours', lambda: C.check_packomania(dict(r, table_value=over), f, TAB, tables({N: over})))
bigger = max(n for n in snap(read)[0] if n > N)
run('cci: a larger N in the table raised above ours', lambda: C.check_packomania(r, f, TAB, tables({bigger: over})))
run('cci: floor raised above ours', lambda: C.check_packomania(dict(r, floor=over), f, TAB, tables()))
run('cci: no floor', lambda: C.check_packomania(dict(r, floor=''), f, TAB, tables()))
run('cci: two centres on top of each other', lambda: C.check_packomania(r, edit(f, overlap), TAB, tables()))
run('cci: one centre on the container wall', lambda: C.check_packomania(r, edit(f, outside), TAB, tables()))
run('cci: one centre row missing', lambda: C.check_packomania(r, edit(f, drop_one), TAB, tables()))
run('cci: first-line radius raised by 1e-9', lambda: C.check_packomania(r, edit(f, raise_radius_line), TAB, tables()))
shutil.rmtree(tmp)
controls_ok = all(not c for n, c in results if n.startswith('control'))
mutants_ok = all(c for n, c in results if not n.startswith('control'))
print('PASS' if controls_ok and mutants_ok else 'FAIL')
sys.exit(0 if controls_ok and mutants_ok else 1)
