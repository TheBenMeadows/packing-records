"""Mutation check for the version 1.7 code tables in check_all.py (brouwer-codes, brouwer-cw): each planted defect
must make the code check fail, and each genuine row must pass.
usage (from the check/ directory): python3 mutate_v17.py   -> last line PASS or FAIL"""
import csv, os, sys, tempfile
sys.path.insert(0, os.getcwd())
import check_all as C

rows = {(r['table'], r['cell']): r for r in csv.DictReader(open('../cells.csv')) if r['table'] in C.CODE_TABLES}
T = C.codes_table()
tmp = tempfile.mkdtemp()
results = []


def run(name, fn):
    try:
        msg, _ = fn()
    except Exception as e:
        msg = ['error %r' % (e,)]
    results.append((name, bool(msg)))
    label = ('clean   ' if not msg else 'FLAGGED ') if name.startswith('control') else ('caught  ' if msg else 'MISSED  ')
    print(label + name, '|', '; '.join(msg)[:150])


def words_of(r):
    lines = open(os.path.join('..', r['file'])).read().splitlines()
    return [l for l in lines if l.strip() and not l.startswith('#')]


def planted(r, words, row=None):
    """Write `words` to a temporary file and check them as row `r` (with an edited copy of the row if given)."""
    path = os.path.join(tmp, os.path.basename(r['file']))
    open(path, 'w').write('# planted\n' + '\n'.join(words) + '\n')
    rr = dict(row or r)
    return C.check_code(rr, path, T)


def symbol(w, k, c):
    return w[:k] + c + w[k + 1:]


a3 = rows[('brouwer-codes', 'A3-15-10')]
a4 = rows[('brouwer-codes', 'A4-12-8')]
a5 = rows[('brouwer-codes', 'A5-9-6')]
nm = rows[('brouwer-codes', 'N-4-10-7')]
cw = rows[('brouwer-cw', '30-12-9')]
cw2 = rows[('brouwer-cw', '29-10-8')]

for key, r in sorted(rows.items()):
    run('control %s %s' % key, lambda r=r: C.check_code(r, os.path.join('..', r['file']), T))

w = words_of(a3)
run('A3(15,10): last word replaced by the first (distance 0)', lambda: planted(a3, w[:-1] + [w[0]]))
w = words_of(a4)
run('A4(12,8): symbol 4 in a quaternary word', lambda: planted(a4, [symbol(w[0], 3, '4')] + w[1:]))
w = words_of(a5)
run('A5(9,6): one word one coordinate short', lambda: planted(a5, [w[0][:-1]] + w[1:]))
w = words_of(nm)
run('N(4,10,7): symbol 2 at a binary coordinate', lambda: planted(nm, [symbol(w[1], 0, '2')] + [w[0]] + w[2:]))
w = words_of(cw)
run('A(30,12,9): one word with weight 10', lambda: planted(cw, [symbol(w[0], w[0].index('0'), '1')] + w[1:]))
run('A(30,12,9): one word dropped, 44 words = the earlier lower bound', lambda: planted(cw, w[1:]))
w2 = words_of(cw2)
# swap a 1 and a 0 inside one word: weight stays 8, the word moves to distance 2 from where it was
k1, k0 = w2[0].index('1'), w2[0].index('0')
near = symbol(symbol(w2[0], k1, '0'), k0, '1')
run('A(29,10,8): an extra word at distance 2 from another', lambda: planted(cw2, w2 + [near],
    dict(cw2, our_value=str(len(w2) + 1))))
run('A(30,12,9): table value differs from tables/', lambda: planted(cw, w, dict(cw, table_value='43')))
run('A3(15,10): upper bound differs from tables/', lambda: planted(a3, words_of(a3), dict(a3, bound='40')))
T2 = dict(T)
T2[('brouwer-codes', 'A3-15-10')] = dict(T[('brouwer-codes', 'A3-15-10')], before='31')
run('A3(15,10): table printed 31 before (no gain)', lambda: C.check_code(dict(a3, table_value='31'),
    os.path.join('..', a3['file']), T2))
T3 = dict(T)
T3[('brouwer-codes', 'A3-15-10')] = dict(T[('brouwer-codes', 'A3-15-10')], upper='30')
run('A3(15,10): upper bound 30 below the word count', lambda: C.check_code(dict(a3, bound='30'),
    os.path.join('..', a3['file']), T3))

ok = all(f is (not n.startswith('control')) for n, f in results)
print('defects %d, controls %d' % (sum(not n.startswith('control') for n, _ in results),
                                    sum(n.startswith('control') for n, _ in results)))
print('PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
