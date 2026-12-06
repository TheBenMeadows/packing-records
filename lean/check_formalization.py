#!/opt/homebrew/bin/python3
"""Check lean/formalization.yaml against the files of the tree.

For every claim under alignment.claims, every listed declaration must be
declared with that fully qualified name (theorem, lemma, def, abbrev or
structure) in the listed Lean file, every listed file must exist, every
stated_in file must exist and contain a heading with the section name, and
every comparator_config must exist and list each theorem or lemma of its
claim (definitions and structures are not theorems and are not looked up).
Checks are text searches; Lean is not run.

Usage: python3 check_formalization.py [path/to/formalization.yaml]
Exit status 0 when every check passes, 1 otherwise, with one line per failure.
"""
import json
import os
import re
import sys

STATUSES = ('formalized', 'partially', 'not formalized', 'unverified')
KEY_RE = re.compile(r'^([A-Za-z_][\w-]*):(?: (.*))?$')
DECL_RE = re.compile(
    r'^(?:@\[[^\]]*\]\s*)*'
    r'(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*'
    r'(theorem|lemma|def|abbrev|structure)\s+([^\s(:{\[]+)')
NS_RE = re.compile(r'^namespace\s+(\S+)')
SECTION_RE = re.compile(r'^section\b')
END_RE = re.compile(r'^end\b')


# --- YAML subset -----------------------------------------------------------

def scalar(text):
    text = text.strip()
    if text.startswith('"') or text.startswith('['):
        return json.loads(text)
    if text in ('', '~', 'null'):
        return None
    if re.fullmatch(r'-?\d+', text):
        return int(text)
    return text


def yaml_lines(raw):
    out = []
    for lineno, line in enumerate(raw.splitlines(), 1):
        stripped = line.strip()
        if not stripped or stripped.startswith('#'):
            continue
        if '\t' in line[:len(line) - len(line.lstrip())]:
            raise ValueError('line %d: tab in indentation' % lineno)
        out.append([len(line) - len(line.lstrip(' ')), stripped, lineno])
    return out


def parse_block(lines, i, indent):
    if lines[i][1].startswith('- ') or lines[i][1] == '-':
        return parse_seq(lines, i, indent)
    return parse_map(lines, i, indent)


def parse_map(lines, i, indent):
    result = {}
    while i < len(lines) and lines[i][0] == indent and not lines[i][1].startswith('- '):
        m = KEY_RE.match(lines[i][1])
        if not m:
            raise ValueError('line %d: expected key: value' % lines[i][2])
        key, rest = m.group(1), m.group(2)
        if key in result:
            raise ValueError('line %d: duplicate key %s' % (lines[i][2], key))
        i += 1
        if rest is not None and rest.strip():
            result[key] = scalar(rest)
        elif i < len(lines) and lines[i][0] > indent:
            result[key], i = parse_block(lines, i, lines[i][0])
        else:
            result[key] = None
    if i < len(lines) and lines[i][0] > indent:
        raise ValueError('line %d: unexpected indentation' % lines[i][2])
    return result, i


def parse_seq(lines, i, indent):
    result = []
    while i < len(lines) and lines[i][0] == indent and lines[i][1].startswith('- '):
        content = lines[i][1][2:].strip()
        if KEY_RE.match(content):
            lines[i] = [indent + 2, content, lines[i][2]]
            item, i = parse_map(lines, i, indent + 2)
        else:
            item = scalar(content)
            i += 1
        result.append(item)
    return result, i


def load_yaml(path):
    with open(path, encoding='utf-8') as f:
        lines = yaml_lines(f.read())
    if not lines:
        return {}
    data, i = parse_block(lines, 0, lines[0][0])
    if i != len(lines):
        raise ValueError('line %d: not parsed' % lines[i][2])
    return data


# --- Lean text search ------------------------------------------------------

def lean_declarations(path):
    """Map from fully qualified name to keyword for the declarations of a Lean file."""
    names = {}
    stack = []
    with open(path, encoding='utf-8') as f:
        for line in f:
            ns = NS_RE.match(line)
            if ns:
                stack.append(ns.group(1))
                continue
            if SECTION_RE.match(line):
                stack.append('')
                continue
            if END_RE.match(line):
                if stack:
                    stack.pop()
                continue
            decl = DECL_RE.match(line)
            if decl:
                prefix = '.'.join(part for part in stack if part)
                name = decl.group(2)
                names[prefix + '.' + name if prefix else name] = decl.group(1)
    return names


def headings(path):
    with open(path, encoding='utf-8') as f:
        return {line.lstrip('#').strip().replace('`', '')
                for line in f if line.startswith('#')}


# --- Checks ----------------------------------------------------------------

class Checker:
    def __init__(self, lean_dir, root):
        self.lean_dir = lean_dir
        self.root = root
        self.failures = []
        self.decl_cache = {}
        self.heading_cache = {}
        self.comparator_cache = {}

    def fail(self, claim_id, message):
        self.failures.append('%s: %s' % (claim_id, message))

    def declared(self, rel):
        if rel not in self.decl_cache:
            self.decl_cache[rel] = lean_declarations(os.path.join(self.lean_dir, rel))
        return self.decl_cache[rel]

    def comparator_names(self, rel):
        if rel not in self.comparator_cache:
            with open(os.path.join(self.lean_dir, rel), encoding='utf-8') as f:
                self.comparator_cache[rel] = set(json.load(f).get('theorem_names', []))
        return self.comparator_cache[rel]

    def check_declarations(self, cid, decls):
        if not isinstance(decls, list):
            self.fail(cid, 'declarations is not a list')
            return []
        theorems = []
        for d in decls:
            if not isinstance(d, dict) or not d.get('name') or not d.get('file'):
                self.fail(cid, 'declaration without name and file: %r' % (d,))
                continue
            if not os.path.isfile(os.path.join(self.lean_dir, d['file'])):
                self.fail(cid, 'file not found: lean/%s' % d['file'])
            elif d['name'] not in self.declared(d['file']):
                self.fail(cid, 'no theorem/lemma/def/abbrev/structure %s in lean/%s'
                          % (d['name'], d['file']))
            elif self.declared(d['file'])[d['name']] in ('theorem', 'lemma'):
                theorems.append(d['name'])
        return theorems

    def check_stated_in(self, cid, places):
        for place in places or []:
            rel = place.get('file') if isinstance(place, dict) else None
            path = os.path.join(self.root, rel or '')
            if not rel or not os.path.isfile(path):
                self.fail(cid, 'stated_in file not found: %r' % (rel,))
                continue
            if path not in self.heading_cache:
                self.heading_cache[path] = headings(path)
            section = (place.get('section') or '').replace('`', '')
            if section and section not in self.heading_cache[path]:
                self.fail(cid, 'no heading %r in %s' % (section, rel))

    def check_comparator(self, cid, rel, names):
        if not os.path.isfile(os.path.join(self.lean_dir, rel)):
            self.fail(cid, 'comparator_config not found: lean/%s' % rel)
            return
        listed = self.comparator_names(rel)
        for name in names:
            if name not in listed:
                self.fail(cid, '%s not in theorem_names of lean/%s' % (name, rel))

    def check_claim(self, claim):
        cid = claim.get('id') or '<no id>'
        status = claim.get('status')
        if status not in STATUSES:
            self.fail(cid, 'status %r is not one of %s' % (status, ', '.join(STATUSES)))
        if status == 'unverified' and not claim.get('reason'):
            self.fail(cid, 'unverified without reason')
        if not claim.get('claim'):
            self.fail(cid, 'no claim text')
        if not claim.get('stated_in'):
            self.fail(cid, 'no stated_in')
        self.check_stated_in(cid, claim.get('stated_in'))
        decls = claim.get('declarations') or []
        theorems = self.check_declarations(cid, decls)
        if status in ('formalized', 'partially') and not decls and not claim.get('reason'):
            self.fail(cid, '%s claim with no declarations and no reason' % status)
        if claim.get('comparator_config'):
            self.check_comparator(cid, claim['comparator_config'], theorems)


def main(argv):
    lean_dir = os.path.dirname(os.path.abspath(__file__))
    path = argv[1] if len(argv) > 1 else os.path.join(lean_dir, 'formalization.yaml')
    try:
        data = load_yaml(path)
    except (OSError, ValueError) as e:
        print('FAIL: cannot read %s: %s' % (path, e))
        return 1
    claims = ((data.get('alignment') or {}).get('claims')) or []
    if not claims:
        print('FAIL: no alignment.claims in %s' % path)
        return 1
    checker = Checker(lean_dir, os.path.dirname(lean_dir))
    ids = [c.get('id') for c in claims]
    for dup in sorted({i for i in ids if ids.count(i) > 1}):
        checker.fail(dup, 'duplicate id')
    for claim in claims:
        checker.check_claim(claim)
    for line in checker.failures:
        print('FAIL ' + line)
    counts = {}
    for c in claims:
        counts[c.get('status')] = counts.get(c.get('status'), 0) + 1
    summary = ', '.join('%s %d' % (s, counts.get(s, 0)) for s in STATUSES)
    print('%d claims (%s), %d failures' % (len(claims), summary, len(checker.failures)))
    return 1 if checker.failures else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
