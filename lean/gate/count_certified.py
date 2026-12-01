#!/usr/bin/env python3
"""Count the cells whose Lean certificate in this tree matches the data file in this tree.

A cell of the seven distance tables counts when it is listed in cells_scope.txt, its manifest row
records the sha256 that ../cells.csv gives for its file (links_manifest.tsv for a Grassmannian
cell, points_manifest.tsv for the others), and the result files hold an `ok` line for each of its
modules (cells_results.tsv and links_results.tsv, or points_results.tsv). A code counts when the
sha256 in codes_manifest.tsv is that of its words file. The bracket cells are listed with the
lower end k / 10^10, the upper end and the width of the interval.

Usage: python3 -I gate/count_certified.py   (from lean/, or from anywhere)
"""
import csv
import hashlib
import os
import re
import sys
from fractions import Fraction

LEAN = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROOT = os.path.dirname(LEAN)
GRASS = 'grassmannian'
TABLES = [GRASS, 'spherical-codes', 'game-of-sloanes', 'packomania-hsp4', 'packomania-hsp5',
          'packomania-hsp6', 'packomania-scu']
BRACKET_FILES = ['Packing/Cert/OptimalCells.lean', 'Packing/Cert/Optimal_6_3_17.lean']


def tsv(name):
    with open(os.path.join(LEAN, name), newline='') as f:
        return list(csv.DictReader(f, delimiter='\t'))


def ok_modules(name):
    ok = set()
    with open(os.path.join(LEAN, name)) as f:
        for line in f:
            p = line.rstrip('\n').split('\t')
            if len(p) >= 2 and p[1] == 'ok':
                ok.add(p[0])
    return ok


def load_scope():
    with open(os.path.join(LEAN, 'cells_scope.txt')) as f:
        return [tuple(l.strip().split(':', 1)) for l in f if l.strip() and not l.startswith('#')]


def certified_cells():
    """Per table: cells in the scope, and those whose certificate matches the current file."""
    with open(os.path.join(ROOT, 'cells.csv'), newline='') as f:
        rows = list(csv.DictReader(f))
    sha = {(r['table'], r['cell']): r['file_sha256'] for r in rows}
    total = {t: sum(1 for r in rows if r['table'] == t) for t in TABLES}
    lman = {r['cell']: r['sha256'] for r in tsv('links_manifest.tsv')}
    pman = {(r['table'], r['cell']): (r['module'], r['sha256']) for r in tsv('points_manifest.tsv')}
    cres, lres, pres = (ok_modules(n) for n in
                        ('cells_results.tsv', 'links_results.tsv', 'points_results.tsv'))
    scoped = {t: 0 for t in TABLES}
    match = {t: 0 for t in TABLES}
    for table, cell in load_scope():
        scoped[table] += 1
        if (table, cell) not in sha:
            continue
        if table == GRASS:
            u = cell.replace('-', '_')
            ok = ((u in cres or 'C_' + u in cres) and 'L_' + u in lres
                  and lman.get(cell) == sha[(table, cell)])
        else:
            module, s = pman.get((table, cell), (None, None))
            ok = module in pres and s == sha[(table, cell)]
        match[table] += ok
    return total, scoped, match


def codes():
    n = good = 0
    for r in tsv('codes_manifest.tsv'):
        n += 1
        with open(os.path.join(ROOT, r['words_file']), 'rb') as f:
            good += hashlib.sha256(f.read()).hexdigest() == r['sha256']
    return n, good


def brackets():
    out = []
    for name in BRACKET_FILES:
        text = open(os.path.join(LEAN, name)).read()
        for m, n, N, k, hi in re.findall(
                r'GrassBracket (\d+) (\d+) (\d+) \((\d+) / 10 \^ 10\) \(([\d /]+)\)', text):
            hi = hi.replace(' ', '')
            width = Fraction(hi) - Fraction(int(k), 10 ** 10)
            out.append(('%s-%s-%s' % (m, n, N), int(k), hi, width))
    return out


def main():
    total, scoped, match = certified_cells()
    print('table\tcells\tin_scope\tcertificate_matches_file')
    for t in TABLES:
        print('%s\t%d\t%d\t%d' % (t, total[t], scoped[t], match[t]))
    print('all\t%d\t%d\t%d' % (sum(total.values()), sum(scoped.values()), sum(match.values())))
    n, good = codes()
    print('codes\t%d\t%d\t%d' % (n, n, good))
    print('\nbracket\tk\tupper\twidth\twidth_float')
    for cell, k, hi, width in brackets():
        print('%s\t%d\t%s\t%s\t%.3g' % (cell, k, hi, width, float(width)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
