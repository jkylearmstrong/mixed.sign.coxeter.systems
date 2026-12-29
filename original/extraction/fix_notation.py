#!/usr/bin/env python3
"""Apply notation fixes to clean JSON files (subscript tildes/Gamma-minus, calligraphic O, stray brackets, 2.43 trim)."""
import json
import re
import sys

from paths import WORK

BASE = str(WORK) + '/'
FILES = ['clean_ch2a.json', 'clean_ch2b.json', 'clean_ch3a.json', 'clean_ch3b.json']

# global replacements (verified via glyph positions: minus is subscript in A-tilde/A-minus and Gamma-minus)
GLOBAL = [
    ('\\widetilde{A}^{-2}', '\\widetilde{A}_{-2}'),
    ('\\widetilde{A}^{-n}', '\\widetilde{A}_{-n}'),
    ('\\widetilde{A}^{-4}', '\\widetilde{A}_{-4}'),
    ('\\widetilde{A}^{-(n)}', '\\widetilde{A}_{-(n)}'),
    ('\\widetilde{A}^{-}_n', '\\widetilde{A}_{-n}'),
    ('\\Gamma^-', '\\Gamma_{-}'),
]

# A graph name with any number of signs: A_2(+, -), A_5(-, +, +, +, +), A_{10}(...)
GRAPH_NAME_BRACKET = re.compile(r'(A_(?:\d|\{\d+\})\(\s*[+-](?:\s*,\s*[+-])*\s*\))\]')


def strip_stray_brackets(t):
    """Drop a ']' right after a graph name, e.g. 'A_3(+, +, -)]', but only when no
    '[' is open before it, so the closing bracket of '[A_2(+, -)]' is kept (#83)."""
    out, last = [], 0
    for m in GRAPH_NAME_BRACKET.finditer(t):
        before = ''.join(out) + t[last:m.end() - 1]  # text kept so far, up to the ']'
        if before.count('[') > before.count(']'):
            continue  # the ']' closes an open '['
        out.append(t[last:m.end() - 1])
        last = m.end()
    out.append(t[last:])
    return ''.join(out)


def fix_text(t):
    for a, b in GLOBAL:
        t = t.replace(a, b)
    return strip_stray_brackets(t)

count = 0
for n in FILES:
    arr = json.load(open(BASE + n, encoding='utf-8'))
    for it in arr:
        for f in ['statement', 'proof', 'notes']:
            new = fix_text(it[f])
            if new != it[f]:
                count += 1
                it[f] = new

# targeted calligraphic O fixes (standalone subgroup O; O(V) stays plain)
targeted = {
    ('clean_ch2a.json', '2.8', 'statement'): [
        ('We use O for the subgroup of O(V)', 'We use \\mathcal{O} for the subgroup of O(V)'),
    ],
    ('clean_ch2a.json', '2.29', 'statement'): [
        ('P \\in O with', 'P \\in \\mathcal{O} with'),
        ('The set O is precisely', 'The set \\mathcal{O} is precisely'),
    ],
    ('clean_ch2a.json', '2.30', 'statement'): [
        ('P \\in O then', 'P \\in \\mathcal{O} then'),
    ],
    ('clean_ch2a.json', '2.32', 'statement'): [
        ('P \\in O then', 'P \\in \\mathcal{O} then'),
    ],
    ('clean_ch2a.json', '2.32', 'proof'): [
        ('Let P \\in O with', 'Let P \\in \\mathcal{O} with'),
        ('since P \\in O then', 'since P \\in \\mathcal{O} then'),
    ],
}
for (fn, num, field), reps in targeted.items():
    arr = json.load(open(BASE + fn, encoding='utf-8'))
    it = next(x for x in arr if x['number'] == num)
    for a, b in reps:
        if a not in it[field]:
            if b not in it[field]:
                print('WARN: not found:', fn, num, field, a[:40])
        else:
            it[field] = it[field].replace(a, b)
            count += 1
    json.dump(arr, open(BASE + fn, 'w', encoding='utf-8', newline='\n'), indent=1, ensure_ascii=False)

# re-dump all files with fixes
for n in FILES:
    arr = json.load(open(BASE + n, encoding='utf-8'))
    for it in arr:
        for f in ['statement', 'proof', 'notes']:
            it[f] = fix_text(it[f])
    json.dump(arr, open(BASE + n, 'w', encoding='utf-8', newline='\n'), indent=1, ensure_ascii=False)

# 2.43: the printed definition is followed by a sentence restating Theorem 1.4. It is
# not part of Definition 2.43, so it is dropped, and the dropped text is kept in the
# notes so the trim can be audited from the clean JSON alone (#79).
DROPPED_243 = ('Theorem 1.4, which states that if \\Gamma is a bipartite reflection diagram '
               'then (W, S, B(\\Gamma)) is conjugate to (W, S, B(\\Gamma_{-})) by an element '
               'of \\mathcal{O}.')
NOTE_243 = ('The printed sentence after the definition restates Theorem 1.4 and is not part '
            'of Definition 2.43, so it is dropped from the statement. Dropped text: "'
            + DROPPED_243 + '"')
arr = json.load(open(BASE + 'clean_ch2b.json', encoding='utf-8'))
it = next(x for x in arr if x['number'] == '2.43')
marker = ' Theorem 1.4, which states that'
if marker in it['statement']:
    head, _, tail = it['statement'].partition(marker)
    if '.' in tail[:-1]:
        sys.exit('2.43: text follows the Theorem 1.4 sentence; refusing to trim it')
    it['statement'] = head.rstrip()
    count += 1
if it['notes'] != NOTE_243:
    it['notes'] = NOTE_243
    count += 1
json.dump(arr, open(BASE + 'clean_ch2b.json', 'w', encoding='utf-8', newline='\n'), indent=1, ensure_ascii=False)

print('applied', count, 'fixes')
# verify leftovers
bad = 0
for n in FILES:
    arr = json.load(open(BASE + n, encoding='utf-8'))
    for it in arr:
        for f in ['statement', 'proof']:
            if '\\Gamma^-' in it[f] or '\\widetilde{A}^{-' in it[f]:
                print('LEFTOVER:', n, it['number'])
                bad += 1
print('leftovers:', bad)
if bad:
    sys.exit(1)
