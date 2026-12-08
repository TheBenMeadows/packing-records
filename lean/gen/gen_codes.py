#!/opt/homebrew/bin/python3
"""Write the Lean certificate files for codes with a given minimum Hamming distance.

Usage: gen_codes.py SPEC WORDS [--plant dup|close|weight|long|count]

SPEC names the table entry: Aq-n-d-M for A_q(n,d) >= M (all coordinates over an
alphabet of size q), N-m-n-d-M for N(m,n,d) >= M on the mixed binary/ternary
table (m binary coordinates first, then n ternary ones), or CW-n-d-w-M for
A(n,d,w) >= M on the table of binary constant-weight codes. WORDS is a text file
with one word per line, one digit per coordinate; text after '#' is ignored.

Writes, under lean/:

  Packing/Code/Cells/<SPEC>.lean   the words as data, one theorem `checkCode ... = true`
                                   (`checkCW` for CW) closed by kernel evaluation, and
                                   the statement `HasCode q n d M`, `HasBinTerCode m n d M`
                                   or `HasCWCode n d w M`; '-' in SPEC becomes '_'

The file header records the sha256 of WORDS. Before writing, the words are checked
here in exact integer arithmetic (length, alphabet, number of words, every pair at
distance >= d), so a file that does not meet SPEC stops the run.

A constant-weight code is checked by `checkCW` (Packing/Code/CheckCW.lean): each word
is written as one number whose digits in base 2^s are its symbols, symbol i being the
i-th character of its line, with s the least such that 2^s >= n + 2. Before writing, the
words are checked here twice, as bit strings and in that encoding the way `checkCW`
computes: count, length, symbols 0 or 1, weight w, every pair at distance >= d. A code
with more than CW_SPLIT pairs is checked in blocks of at most CW_BLOCK words: one
theorem for the count and the words, one per block and one per pair of blocks for the
distances (Packing/Cert/CheckBlocks.lean), joined by `checkCW_of_blocks`.

--plant writes a deliberately broken copy under the name P_<plant>_<SPEC>, which must
fail to compile: `dup` replaces the last word by a copy of the first, `close` changes one
symbol of one word so that exactly the minimum distance drops to d-1 (for CW, swaps a one
and a zero of one word so that the minimum distance drops to d-2). For CW only: `long`
moves the first one of a word to coordinate n, past the end; `weight` and `count` state
w+1 and M+1 for the same words. These copies skip the Python check.
"""
import hashlib
import os
import re
import sys
from itertools import combinations

LEAN = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def parse_spec(spec):
    m = re.fullmatch(r'A(\d+)-(\d+)-(\d+)-(\d+)', spec)
    if m:
        q, n, d, M = map(int, m.groups())
        return {'alph': [q] * n, 'd': d, 'M': M,
                'qs': 'List.replicate %d %d' % (n, q),
                'stmt': 'HasCode %d %d %d %d' % (q, n, d, M), 'sound': 'hasCode_of_check',
                'meaning': 'A_%d(%d,%d) >= %d' % (q, n, d, M)}
    m = re.fullmatch(r'N-(\d+)-(\d+)-(\d+)-(\d+)', spec)
    if m:
        b, t, d, M = map(int, m.groups())
        return {'alph': [2] * b + [3] * t, 'd': d, 'M': M,
                'qs': 'List.replicate %d 2 ++ List.replicate %d 3' % (b, t),
                'stmt': 'HasBinTerCode %d %d %d %d' % (b, t, d, M),
                'sound': 'hasBinTerCode_of_check',
                'meaning': 'N(%d,%d,%d) >= %d' % (b, t, d, M)}
    m = re.fullmatch(r'CW-(\d+)-(\d+)-(\d+)-(\d+)', spec)
    if m:
        n, d, w, M = map(int, m.groups())
        return {'cw': True, 'n': n, 'd': d, 'w': w, 'M': M,
                'meaning': 'A(%d,%d,%d) >= %d' % (n, d, w, M)}
    raise SystemExit('bad SPEC %r' % spec)


def read_words(path):
    words = []
    for line in open(path):
        w = line.split('#', 1)[0].strip()
        if w:
            words.append([int(ch) for ch in w])
    return words


def verify(words, sp):
    alph, d, M = sp['alph'], sp['d'], sp['M']
    if len(words) != M:
        raise SystemExit('%d words, SPEC says %d' % (len(words), M))
    for w in words:
        if len(w) != len(alph) or any(not 0 <= s < q for s, q in zip(w, alph)):
            raise SystemExit('word %s does not fit the alphabets' % ''.join(map(str, w)))
    md = min(sum(a != b for a, b in zip(x, y)) for x, y in combinations(words, 2))
    if md < d:
        raise SystemExit('minimum distance %d < %d' % (md, d))
    return md


def plant(words, sp, kind):
    words = [list(w) for w in words]
    if kind == 'dup':
        words[-1] = list(words[0])
    elif kind == 'close':
        # the first single-symbol change that leaves every pair at distance >= d-1 and one
        # pair at exactly d-1
        d, alph = sp['d'], sp['alph']
        for i, k in ((i, k) for i in range(len(words)) for k in range(len(alph))):
            for s in range(alph[k]):
                if s == words[i][k]:
                    continue
                w = list(words[i])
                w[k] = s
                dist = min(sum(a != b for a, b in zip(w, x)) for j, x in enumerate(words) if j != i)
                if dist == d - 1:
                    words[i] = w
                    return words
        raise SystemExit('no single change gives distance d-1')
    else:
        raise SystemExit('bad --plant %r' % kind)
    return words


# A constant-weight code with more pairs than CW_SPLIT is checked in blocks of at most
# CW_BLOCK words: the kernel's memory grows with the number of pairs evaluated in one theorem.
CW_SPLIT = 400_000
CW_BLOCK = 800


def cw_base(n):
    """The least s with 2^s >= n + 2: then n < 2^s - 1 and `checkCW` accepts s."""
    s = 1
    while 2 ** s < n + 2:
        s += 1
    return s


def cw_encode(word, s):
    return sum(ch << (s * i) for i, ch in enumerate(word))


def dist(x, y):
    return sum(a != b for a, b in zip(x, y))


def verify_cw(words, sp):
    n, d, w, M = sp['n'], sp['d'], sp['w'], sp['M']
    if len(words) != M:
        raise SystemExit('%d words, SPEC says %d' % (len(words), M))
    for x in words:
        if len(x) != n or any(ch not in (0, 1) for ch in x) or sum(x) != w:
            raise SystemExit('word %s does not have length %d and weight %d'
                             % (''.join(map(str, x)), n, w))
    bits = [int(''.join(map(str, x)), 2) for x in words]
    md = min(bin(a ^ b).count('1') for a, b in combinations(bits, 2))
    if md < d:
        raise SystemExit('minimum distance %d < %d' % (md, d))
    s = cw_base(n)
    m = 2 ** s - 1
    enc = [cw_encode(x, s) for x in words]
    if any(x % m != w for x in enc) or any((a ^ b) % m < d for a, b in combinations(enc, 2)):
        raise SystemExit('the base 2^%d numbers do not give the weights and distances' % s)
    return md


def cw_swaps(x):
    """The words with the same weight as x at distance 2 from x."""
    ones = [k for k, ch in enumerate(x) if ch]
    zeros = [k for k, ch in enumerate(x) if not ch]
    for a in ones:
        for b in zeros:
            y = list(x)
            y[a], y[b] = 0, 1
            yield y


def plant_cw(words, sp, kind):
    words = [list(x) for x in words]
    if kind == 'dup':
        words[-1] = list(words[0])
        return words
    if kind in ('count', 'weight'):
        return words
    if kind == 'long':
        x = words[0]
        k = x.index(1)
        words[0] = x[:k] + [0] + x[k + 1:] + [1]
        return words
    if kind != 'close':
        raise SystemExit('bad --plant %r' % kind)
    for i, x in enumerate(words):
        for y in cw_swaps(x):
            if min(dist(y, z) for j, z in enumerate(words) if j != i) == sp['d'] - 2:
                words[i] = y
                return words
    raise SystemExit('no swap gives distance d-2')


def lean_nats(xs):
    return '[\n' + ',\n'.join('  %d' % x for x in xs) + ']'


def cw_blocks(mod, args, enc):
    """The data and the theorem `ok_<mod>`, in blocks when there are more than CW_SPLIT pairs."""
    data = 'set_option maxRecDepth 100000 in\nnoncomputable def w_%s : List Nat := %s\n\n'
    tail = 'theorem ok_%s : checkCW %s w_%s = true := by\n  decide +kernel\n\n'
    if len(enc) * (len(enc) - 1) // 2 <= CW_SPLIT:
        return data % (mod, lean_nats(enc)) + tail % (mod, args, mod)
    s, d = args.split()[0], args.split()[2]
    rel = '(farCW %s %s)' % (s, d)
    k = -(-len(enc) // CW_BLOCK)
    size = -(-len(enc) // k)
    chunks = [enc[i:i + size] for i in range(0, len(enc), size)]
    if [x for ch in chunks for x in ch] != enc:
        raise SystemExit('the blocks do not concatenate to the data')
    k = len(chunks)
    out = ['set_option maxRecDepth 100000 in\nnoncomputable def s_%s_%d : List Nat := %s\n'
           % (mod, i, lean_nats(ch)) for i, ch in enumerate(chunks, 1)]
    whole = ' ++ ('.join('s_%s_%d' % (mod, i) for i in range(1, k + 1)) + ')' * (k - 1)
    out.append('noncomputable def w_%s : List Nat := %s\n' % (mod, whole))
    out.append('theorem ok_%s_h : headCW %s w_%s = true := by\n  decide +kernel\n'
               % (mod, args, mod))
    for i in range(1, k + 1):
        out.append('theorem ok_%s_p%d : pairwiseB %s s_%s_%d = true := by\n  decide +kernel\n'
                   % (mod, i, rel, mod, i))
        for j in range(i + 1, k + 1):
            out.append('theorem ok_%s_c%d_%d : crossB %s s_%s_%d s_%s_%d = true := by\n'
                       '  decide +kernel\n' % (mod, i, j, rel, mod, i, mod, j))

    def cross(i, js):
        head = 'ok_%s_c%d_%d' % (mod, i, js[0])
        return head if len(js) == 1 else 'crossB_append %s (%s)' % (head, cross(i, js[1:]))

    def pairs(i):
        if i == k:
            return 'ok_%s_p%d' % (mod, i)
        return 'pairwiseB_append ok_%s_p%d (%s) (%s)' % (
            mod, i, cross(i, list(range(i + 1, k + 1))), pairs(i + 1))

    out.append('set_option maxRecDepth 100000 in\n'
               'theorem ok_%s : checkCW %s w_%s = true :=\n  checkCW_of_blocks ok_%s_h (%s)\n'
               % (mod, args, mod, mod, pairs(1)))
    return 'open Packing.Cert (pairwiseB crossB pairwiseB_append crossB_append)\n\n' + \
        '\n'.join(out) + '\n'


def cw_module(spec, sp, words, kind, path, digest):
    M, w = sp['M'], sp['w']
    if kind:
        words = plant_cw(words, sp, kind)
        mod = 'P_%s_%s' % (kind, spec.replace('-', '_'))
        note = '-- PLANTED FAILURE (%s): this file must not compile.\n' % kind
        checked = ''
        if kind == 'count':
            M += 1
        if kind == 'weight':
            w += 1
    else:
        md = verify_cw(words, sp)
        mod = spec.replace('-', '_')
        note = ''
        checked = ('-- Checked before writing: %d words of length %d and weight %d, minimum '
                   'distance %d.\n' % (len(words), sp['n'], sp['w'], md))
    s = cw_base(sp['n'])
    args = '%d %d %d %d %d' % (s, sp['n'], sp['d'], w, M)
    stmt = 'HasCWCode %d %d %d %d' % (sp['n'], sp['d'], w, M)
    meaning = 'A(%d,%d,%d) >= %d' % (sp['n'], sp['d'], w, M)
    text = (
        '-- Generated by gen/gen_codes.py. Do not edit.\n'
        '%s'
        '-- Statement: %s.\n'
        '-- Words: %s, sha256 %s\n'
        '%s'
        '-- Each word is one number: symbol i is digit i in base 2^%d (character i of its line).\n'
        'import Packing.Code.SoundCW\n\n'
        'namespace Packing.Code.Cells\n\n'
        '%s'
        '/-- %s. -/\n'
        'theorem code_%s : %s := hasCWCode_of_check ok_%s\n\n'
        'end Packing.Code.Cells\n'
        % (note, meaning, os.path.basename(path), digest, checked, s,
           cw_blocks(mod, args, [cw_encode(x, s) for x in words]), meaning, mod, stmt, mod))
    return mod, text, meaning


def code_module(spec, sp, words, kind, path, digest):
    if kind:
        words = plant(words, sp, kind)
        mod = 'P_%s_%s' % (kind, spec.replace('-', '_'))
        note = '-- PLANTED FAILURE (%s): this file must not compile.\n' % kind
    else:
        md = verify(words, sp)
        mod = spec.replace('-', '_')
        note = ''
    data = '[\n' + ',\n'.join('  [' + ', '.join(map(str, w)) + ']' for w in words) + ']'
    text = (
        '-- Generated by gen/gen_codes.py. Do not edit.\n'
        '%s'
        '-- Statement: %s.\n'
        '-- Words: %s, sha256 %s\n'
        '%s'
        'import Packing.Code.Sound\n\n'
        'namespace Packing.Code.Cells\n\n'
        'set_option maxRecDepth 100000 in\n'
        'noncomputable def w_%s : List (List Nat) := %s\n\n'
        'theorem ok_%s : checkCode (%s) %d %d w_%s = true := by\n'
        '  decide +kernel\n\n'
        '/-- %s. -/\n'
        'theorem code_%s : %s := %s ok_%s\n\n'
        'end Packing.Code.Cells\n'
        % (note, sp['meaning'], os.path.basename(path), digest,
           '' if kind else '-- Checked before writing: %d words, minimum distance %d.\n'
           % (len(words), md),
           mod, data, mod, sp['qs'], sp['d'], sp['M'], mod, sp['meaning'], mod, sp['stmt'],
           sp['sound'], mod))
    return mod, text, sp['meaning']


def main(argv):
    kind = None
    if len(argv) == 4 and argv[2] == '--plant':
        kind = argv[3]
        argv = argv[:2]
    if len(argv) != 2:
        raise SystemExit(__doc__)
    spec, path = argv
    sp = parse_spec(spec)
    digest = hashlib.sha256(open(path, 'rb').read()).hexdigest()
    words = read_words(path)
    make = cw_module if sp.get('cw') else code_module
    mod, text, meaning = make(spec, sp, words, kind, path, digest)
    outdir = os.path.join(LEAN, 'Packing', 'Code', 'Cells')
    os.makedirs(outdir, exist_ok=True)
    with open(os.path.join(outdir, mod + '.lean'), 'w') as f:
        f.write(text)
    print('%s\t%s\t%s' % (mod, meaning, digest))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
