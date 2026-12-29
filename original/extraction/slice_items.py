#!/usr/bin/env python3
"""Slice numbered mathematical items (with statements/proofs) from the FSU dissertation PDF.

Output: items_raw.json in the working folder (see paths.py)
"""
import json
import re
import sys
from collections import defaultdict

from paths import PDF as PDF_PATH
from paths import WORK

PDF = str(PDF_PATH)
OUT = str(WORK / 'items_raw.json')

TYPES = r'(Definition|Remark|Example|Proposition|Lemma|Corollary|Theorem|Conjecture|Notation|Property|Question)'
# The optional title may hold one level of nested parentheses, e.g. "(Howlett (1978))" (#82).
HEADER_RE = re.compile(r'^\s*' + TYPES
                       + r'\s+(\d+)\.(\d+)\s*(?:\(((?:[^()]|\([^()]*\))*)\))?\s*\.\s*(.*)$')
# A section number alone on its line, or followed by its title on the same line (#82).
SECTION_RE = re.compile(r'^\s*(\d+)\.(\d+)(?:\.(\d+))?(?:\s+([A-Z].*?))?\s*$')
EXPECTED_RANGES = {1: 7, 2: 65, 3: 35}
EXPECTED_ITEMS = sum(EXPECTED_RANGES.values())  # 107
CHAPTER_RE = re.compile(r'^\s*(CHAPTER\s+\d+|APPENDIX\s+[A-D]|Bibliography|Biographical\s+Sketch|ACKNOWLEDGMENTS|ABSTRACT)\s*$', re.I)
PROOF_RE = re.compile(r'^\s*Proof\b(?:\.|\s+of\b)')

LIG = {'\ufb00': 'ff', '\ufb01': 'fi', '\ufb02': 'fl', '\ufb03': 'ffi', '\ufb04': 'ffl'}
PUA = re.compile(r'[\uf800-\uf8ff]')


def normalize(s):
    for k, v in LIG.items():
        s = s.replace(k, v)
    s = PUA.sub('', s)
    return s


def read_lines(pdf_path):
    """Every non-empty text line of the PDF, with fonts, position and page numbers.

    Returns (lines, warnings)."""
    import fitz  # PyMuPDF; only Step 1 needs it

    doc = fitz.open(pdf_path)
    lines, warnings = [], []
    printed_by_pdf = {}
    for pno in range(len(doc)):
        d = doc[pno].get_text('dict', sort=False)
        page_lines = []
        footer_num = None
        for b in d['blocks']:
            if b['type'] != 0:
                continue
            for l in b['lines']:
                spans = [(s['font'], normalize(s['text'])) for s in l['spans']]
                text = ''.join(t for _, t in spans)
                if not text.strip():
                    continue
                page_lines.append({'spans': spans, 'text': text, 'y0': l['bbox'][1], 'x0': l['bbox'][0]})
        for ln in page_lines:
            t = ln['text'].strip()
            if ln['y0'] > 700 and 250 < ln['x0'] < 360 and re.fullmatch(r'\d{1,2}', t):
                footer_num = int(t)
        printed_by_pdf[pno + 1] = footer_num
        for ln in page_lines:
            if ln['y0'] > 700 and re.fullmatch(r'\d{1,2}', ln['text'].strip()):
                continue  # footer
            ln['pdf_page'] = pno + 1
            ln['printed'] = footer_num
            lines.append(ln)

    bad = [(p, v) for p, v in printed_by_pdf.items() if 12 <= p <= 78 and v != p - 11]
    print('page mapping mismatches:', bad)
    for p, v in bad:
        warnings.append(f'PDF page {p}: printed page {v}, expected {p - 11}')
    return lines, warnings


def classify(lines):
    """Set ln['kind'] on every line from its text and the font of its first span."""
    for ln in lines:
        t = ln['text']
        f0 = ln['spans'][0][0]
        ln['kind'] = 'text'
        if CHAPTER_RE.match(t) and f0.startswith('CMBX'):
            ln['kind'] = 'chapter'
            continue
        m = SECTION_RE.match(t)
        if m and f0.startswith('CMBX'):
            ln['kind'] = 'section'
            ln['secnum'] = f"{m.group(1)}.{m.group(2)}" + (f".{m.group(3)}" if m.group(3) else '')
            ln['sectitle'] = (m.group(4) or '').strip()
            continue
        m = HEADER_RE.match(t)
        if m and f0.startswith('CMBX'):
            ln['kind'] = 'item'
            ln['item'] = {
                'type': m.group(1),
                'number': f"{m.group(2)}.{m.group(3)}",
                'title': (m.group(4) or '').strip(),
                'first': (m.group(5) or '').strip(),
            }
            continue
        if PROOF_RE.match(t) and f0.startswith('CMTI'):
            ln['kind'] = 'proof_header'
            ln['proof_of'] = None
            mp = re.match(r'^\s*Proof\s+of\s+(?:' + TYPES.replace('(', '(?:') + r'\s+)?(\d+)\.(\d+)', t)
            if mp:
                ln['proof_of'] = f"{mp.group(1)}.{mp.group(2)}"
            continue
    return lines


def section_titles(lines):
    sections = {}
    for i, ln in enumerate(lines):
        if ln['kind'] == 'section':
            title_parts = [ln['sectitle']] if ln.get('sectitle') else []
            j = i + 1
            while j < len(lines) and lines[j]['kind'] == 'text' and lines[j]['spans'][0][0].startswith('CMBX12'):
                title_parts.append(lines[j]['text'].strip())
                j += 1
            sections[ln['secnum']] = ' '.join(title_parts).strip()
    return sections


def walk(lines):
    """The state machine: attach statement and proof lines to items.

    Returns (items, warnings). Nothing is dropped silently: every case where text is
    discarded or a proof is left open produces a warning (#82)."""
    items, warnings = [], []
    by_number = {}
    current_section = None
    current_chapter = None
    # (mode, item, proof region, closed); mode is 'statement', 'restated' or 'proof'
    collect = None

    def close_open_proof():
        if collect and collect[0] == 'proof' and not collect[3]:
            reg = collect[2]
            warnings.append(f"{collect[1]['number']}: proof on page {reg['page']} ends without a tombstone")

    for ln in lines:
        k = ln['kind']
        if k in ('chapter', 'section', 'item'):
            close_open_proof()
        if k == 'chapter':
            mch = re.match(r'^\s*CHAPTER\s+(\d+)', ln['text'], re.I)
            current_chapter = int(mch.group(1)) if mch else None
            current_section = None
            collect = None
            continue
        if k == 'section':
            current_section = ln['secnum']
            collect = None
            continue
        if k == 'item':
            it = ln['item']
            number = it['number']
            if number in by_number:
                # restated header (e.g. Theorem 1.1 in 2.6.1): its statement is not
                # collected again, but a bare 'Proof.' that follows belongs to it
                collect = ('restated', by_number[number], None, False)
                continue
            item = {
                'number': number, 'type': it['type'], 'title': it['title'],
                'page': ln['printed'], 'pdf_page': ln['pdf_page'],
                'section': current_section or (str(current_chapter) if current_chapter else None),
                'statement_lines': [it['first']] if it['first'] else [],
                'proofs': [],
                'order': len(items),
            }
            if item['page'] is None:
                warnings.append(f"{number}: no printed page number on PDF page {ln['pdf_page']}")
            items.append(item)
            by_number[number] = item
            collect = ('statement', item, None, False)
            continue
        if k == 'proof_header':
            close_open_proof()
            tgt = collect[1] if collect and collect[0] in ('statement', 'restated') else None
            if ln['proof_of']:
                tgt = by_number.get(ln['proof_of'], tgt)
            if tgt is None:
                warnings.append(f"proof header on PDF page {ln['pdf_page']} has no item: {ln['text'].strip()[:60]!r}")
                collect = None
                continue
            reg = {'header': ln['text'].strip(), 'lines': [], 'tail': [], 'page': ln['printed'],
                   'of': ln['proof_of'], 'closed': False}
            tgt['proofs'].append(reg)
            collect = ('proof', tgt, reg, False)
            continue
        if not collect or collect[0] == 'restated':
            continue
        mode, tgt, reg, closed = collect
        if '\u25a0' in ln['text'] and not closed:
            before, _, after = ln['text'].partition('\u25a0')
            if mode == 'proof':
                if before.strip():
                    reg['lines'].append(before)
                reg['closed'] = True
                if after.strip():
                    reg['tail'].append(after)
            else:
                if before.strip():
                    tgt['statement_lines'].append(before)
                warnings.append(f"{tgt['number']}: tombstone inside the statement; "
                                "later lines up to the next header are not collected")
            collect = (mode, tgt, reg, True)
            continue
        if closed:
            if mode == 'proof':
                reg['tail'].append(ln['text'])
            continue
        if mode == 'statement':
            tgt['statement_lines'].append(ln['text'])
        else:
            reg['lines'].append(ln['text'])
    close_open_proof()
    return items, warnings


def validate(items):
    """Problems with the item list as a whole: numbering, count, sections."""
    problems = []
    by_ch = defaultdict(list)
    for it in items:
        ch, n = it['number'].split('.')
        by_ch[int(ch)].append(int(n))
    print('\n--- validation ---')
    for ch in sorted(by_ch):
        nums = sorted(by_ch[ch])
        missing = sorted(set(range(1, max(nums) + 1)) - set(nums))
        print(f'chapter {ch}: {len(nums)} items, range 1..{max(nums)}, missing: {missing}')
    for ch, mx in EXPECTED_RANGES.items():
        missing = sorted(set(range(1, mx + 1)) - set(by_ch.get(ch, [])))
        if missing:
            problems.append(f'chapter {ch}: missing items {missing}')
    if len(items) != EXPECTED_ITEMS:
        problems.append(f'expected {EXPECTED_ITEMS} items, found {len(items)}')
    for it in items:
        if it['section'] is None:
            problems.append(f"{it['number']}: no section")
        elif it['section'].split('.')[0] != it['number'].split('.')[0]:
            problems.append(f"{it['number']}: section {it['section']} is in another chapter")
    return problems


def main():
    lines, warnings = read_lines(PDF)
    classify(lines)
    sections = section_titles(lines)
    print('sections found:', len(sections))
    for k in sorted(sections, key=lambda s: [int(x) for x in s.split('.')]):
        print('  ', k, '=', sections[k][:70])
    items, walk_warnings = walk(lines)
    warnings += walk_warnings
    problems = validate(items)
    for w in warnings:
        print('WARNING:', w)
    json.dump(items, open(OUT, 'w', encoding='utf-8', newline='\n'), indent=1)
    print('\nwrote', OUT, 'with', len(items), 'items')
    if problems:
        for p in problems:
            print('PROBLEM:', p)
        sys.exit(1)


if __name__ == '__main__':
    main()
