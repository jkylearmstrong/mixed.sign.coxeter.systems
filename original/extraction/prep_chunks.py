#!/usr/bin/env python3
"""Prepare transcription chunks from items_raw.json for the 4 chapter chunks."""
import json
import os
import re

from paths import CHUNKS, WORK

# 'Proof.' or 'Proof of Theorem 1.1.': the item number is matched whole, so its dot is
# not mistaken for the end of the header (#76).
PROOF_HEADER_RE = re.compile(r'^\s*Proof(?:\s+of\s+(?:[A-Z][a-z]+\s+)?\d+\.\d+)?\.\s*(.*)$')

def prep(it):
    proofs = []
    for p in it['proofs']:
        header = p['header']
        # body starts with the remainder of the header line after 'Proof.' / 'Proof of X.Y.'
        rest = header
        m = PROOF_HEADER_RE.match(header)
        if m:
            rest = m.group(1).strip()
        body_lines = ([rest] if rest else []) + list(p['lines'])
        proofs.append({
            'page': p['page'],
            'of': p['of'],
            'body': '\n'.join(body_lines),
            'tail_after_qed': '\n'.join(p['tail']),
        })
    return {
        'number': it['number'],
        'type': it['type'],
        'title': it['title'],
        'page': it['page'],
        'section': it['section'],
        'pdf_page_statement': it['pdf_page'],
        'statement_raw': '\n'.join(it['statement_lines']),
        'proofs': proofs,
    }

def main():
    items = json.load(open(WORK / 'items_raw.json', encoding='utf-8'))
    os.makedirs(CHUNKS, exist_ok=True)

    chunks = {
        'ch2a': lambda n: n.startswith('2.') and 1 <= int(n.split('.')[1]) <= 35,
        'ch2b': lambda n: n.startswith('2.') and int(n.split('.')[1]) >= 36,
        'ch3a': lambda n: n.startswith('3.') and 1 <= int(n.split('.')[1]) <= 20,
        'ch3b': lambda n: n.startswith('3.') and int(n.split('.')[1]) >= 21,
    }

    for name, pred in chunks.items():
        sel = [prep(it) for it in items if pred(it['number'])]
        out = CHUNKS / f'{name}.json'
        json.dump(sel, open(out, 'w', encoding='utf-8', newline='\n'), indent=1, ensure_ascii=False)
        print(name, len(sel), 'items ->', out)

    # ch1 for myself
    sel = [prep(it) for it in items if it['number'].startswith('1.')]
    json.dump(sel, open(CHUNKS / 'ch1.json', 'w', encoding='utf-8', newline='\n'), indent=1, ensure_ascii=False)
    print('ch1', len(sel), 'items')


if __name__ == '__main__':
    main()
