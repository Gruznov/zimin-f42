#!/usr/bin/env python3
"""Compare the data stored in the Lean sources with the data of this kit.

The Lean proof of f(4,2) = 18615 works on its own copies of the finite data: the 139834 arcs
of the block graph, the two potential tables, the set U and the word of length 18614.  This
program reads those copies from the text of the Lean sources and compares them with

  * the arcs that stage 1 of the kit recomputed from the definitions (endpoints, weights and
    label sets of all arcs, in the order of Appendix A of the paper);
  * the two tables and the set U supplied with the kit;
  * the witness word supplied with the kit.

It also checks that the literal data cover the whole of each object (139834 consecutive arc
identifiers, 7006 potentials and 3502 prices per table, 7006 cut flags, 18614 letters).
It reads text only: no Lean program is run, and nothing here is part of either proof.

Usage: lean_data_check.py LEAN_PROJECT KIT_ROOT STAGE1_OUTPUT OUTPUT_JSON
"""
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys

N = 3502
START, END = 2*N, 2*N + 1          # vertex numbers of START and END in the Lean sources


def require(ok, message):
    if not ok:
        raise ValueError(message)


def lean_arcs(lean):
    """All records <id, src, dst, weight, [labels]> of Zimin/Data/Full/B*.lean, by identifier."""
    record = re.compile(r'⟨(\d+), (\d+), (\d+), (-?\d+), \[([0-9, ]*)\]⟩')
    arcs = {}
    files = sorted((lean/'Zimin/Data/Full').glob('B*.lean'))
    require(files, 'no arc files in the Lean sources')
    for f in files:
        for m in record.finditer(f.read_text()):
            i = int(m.group(1))
            require(i not in arcs, 'arc identifier %d occurs twice' % i)
            labels = [int(x) for x in m.group(5).split(',')] if m.group(5).strip() else []
            arcs[i] = (int(m.group(2)), int(m.group(3)), int(m.group(4)), labels)
    require(sorted(arcs) == list(range(len(arcs))), 'arc identifiers are not consecutive from 0')
    return [arcs[i] for i in range(len(arcs))], len(files)


def lean_tables(lean):
    """The leaves of the lookup trees of Zimin/Data/Tables.lean, in order, per object."""
    text = (lean/'Zimin/Data/Tables.lean').read_text()
    trees = dict(re.findall(r'^def (\w+) : Tree (?:Int|Bool) := (.*)$', text, flags=re.M))
    values = {name: (int(size), tree) for name, size, tree in
              re.findall(r'^def (\w+) : Values (?:Int|Bool) := ⟨(\d+), (\w+)⟩$', text, flags=re.M)}
    tables = {name: (int(scale), potential, price) for name, scale, potential, price in
              re.findall(r'^def (\w+) : Table := ⟨(\d+), (\w+), (\w+)⟩$', text, flags=re.M)}
    require(set(tables) == {'d0', 'd1'} and 'cut' in values, 'tables d0, d1 or cut not found')

    token = re.compile(r'\(|\)|\.node\b|\.leaf\b|-?\d+|[A-Za-z_]\w*')
    cache = {}

    def leaves(name, depth=0):
        """Leaves of a lookup tree from left to right.  `Tree.get` descends by the key stored in each node
        (`.node n l r`: position i is in l if i < n, otherwise position i - n of r), so it reads position i
        in this order exactly when every key is the number of leaves of its left subtree; this is checked."""
        require(depth < 64 and name in trees, 'unknown tree ' + name)
        if name in cache:
            return cache[name]
        body = trees[name]
        toks = token.findall(body)
        require(''.join(toks) == re.sub(r'\s+', '', body), 'unexpected text in the tree ' + name)
        pos = 0

        def term():
            nonlocal pos
            require(pos < len(toks), 'truncated tree ' + name)
            tok = toks[pos]
            pos += 1
            if tok == '(':
                out = term()
                require(pos < len(toks) and toks[pos] == ')', 'unbalanced parentheses in ' + name)
                pos += 1
                return out
            if tok == '.leaf':
                value = toks[pos:pos + 3]
                require(len(value) == 3 and value[0] == '(' and value[2] == ')', 'bad leaf in ' + name)
                pos += 3
                if value[1] in ('true', 'false'):
                    return [value[1] == 'true']
                require(re.fullmatch(r'-?\d+', value[1]) is not None, 'bad leaf value in ' + name)
                return [int(value[1])]
            if tok == '.node':
                require(pos < len(toks) and toks[pos].isdigit(), 'node without key in ' + name)
                key = int(toks[pos])
                pos += 1
                left = term()
                right = term()
                require(key == len(left), 'a node key of %s is not the size of its left subtree' % name)
                return left + right
            require(tok in trees, 'unexpected reference %s in %s' % (tok, name))
            return leaves(tok, depth + 1)
        out = term()
        require(pos == len(toks), 'trailing text in the tree ' + name)
        cache[name] = out
        return out

    def array(name):
        require(name in values, 'unknown array ' + name)
        size, tree = values[name]
        out = leaves(tree)
        require(len(out) == size, 'declared size of %s differs from the number of its leaves' % name)
        return out
    result = {name: {'scale': scale, 'potential': array(potential), 'price': array(price)}
              for name, (scale, potential, price) in tables.items()}
    return result, array('cut')


def lean_word(lean):
    """The chunks c00, c01, ... of Zimin/F42/Lower/Pages, concatenated as in Witness.lean."""
    chunks = {}
    for f in sorted((lean/'Zimin/F42/Lower/Pages').glob('P*.lean')):
        for name, body in re.findall(r'^def (c\d+) : Word := \[([a-z, ]*)\]', f.read_text(), flags=re.M):
            require(name not in chunks, 'chunk %s occurs twice' % name)
            chunks[name] = ''.join('1' if x.strip() == 'true' else '0' for x in body.split(','))
            require(set(x.strip() for x in body.split(',')) <= {'true', 'false'}, 'bad letter in ' + name)
    witness = (lean/'Zimin/F42/Lower/Witness.lean').read_text()
    order = re.findall(r'^def suffix\d+ : Word := (c\d+) \+\+ suffix\w+', witness, flags=re.M)
    require(re.search(r'^def witness : Word := suffix00$', witness, flags=re.M) is not None, 'witness is not suffix00')
    require(re.search(r'^def suffixEnd : Word := \[\]$', witness, flags=re.M) is not None, 'suffixEnd is not empty')
    names = sorted(order)
    require(names == sorted(chunks) and names == ['c%02d' % i for i in range(len(names))],
            'the chunks of the witness are not c00, c01, ... without gaps')
    chain = re.findall(r'^def suffix(\d+) : Word := c(\d+) \+\+ suffix(\d+|End)$', witness, flags=re.M)
    require(len(chain) == len(names) == len(re.findall(r'^def suffix\d+ : Word', witness, flags=re.M)),
            'unexpected definition of a suffix of the witness')
    require(sorted(int(a) for a, _, _ in chain) == list(range(len(names))), 'the suffixes are not suffix00, ...')
    for a, b, c in chain:
        require(int(a) == int(b), 'suffix%s does not begin with its own chunk' % a)
        require(c == ('End' if int(a) == len(names) - 1 else '%02d' % (int(a) + 1)),
                'suffix%s is not continued by the next suffix' % a)
    return ''.join(chunks[n] for n in names), len(names)


def kit_table(path):
    pin, pout, eta, mu, nu = {}, {}, {}, None, None
    for line in gzip.open(path, 'rt'):
        if line.startswith('#') or not line.strip():
            continue
        kind, t, v = line.split()
        t, v = int(t), int(v)
        if kind == 'IN':
            require(t not in pin, 'IN twice'); pin[t] = v
        elif kind == 'OUT':
            require(t not in pout, 'OUT twice'); pout[t] = v
        elif kind == 'PACK':
            require(t not in eta, 'PACK twice'); eta[t] = v
        elif kind == 'MU':
            require(mu is None, 'MU twice'); mu = v
        elif kind == 'NU':
            require(nu is None, 'NU twice'); nu = v
        else:
            raise ValueError('unknown line in ' + path.name)
    require(sorted(pin) == sorted(pout) == sorted(eta) == list(range(N)) and mu is not None and nu is not None,
            'incomplete table ' + path.name)
    # The Lean sources store one potential per vertex: in(t) -> t, out(t) -> N + t, START, END.
    potential = [pin[t] for t in range(N)] + [pout[t] for t in range(N)] + [-mu, nu]
    return potential, [eta[t] for t in range(N)]


def main():
    require(len(sys.argv) == 5, __doc__)
    lean, kit, stage1, target = map(Path, sys.argv[1:])
    report = {}
    # Arcs.
    arcs, files = lean_arcs(lean)
    columns = json.loads(gzip.decompress((stage1/'column_data.json.gz').read_bytes()))
    require(columns['n'] == N, 'stage 1 reports a different number of labels')
    cols = columns['columns']
    require(len(arcs) == len(cols) == 139834, 'number of arcs: Lean %d, kit %d' % (len(arcs), len(cols)))

    def vertex(v):                    # stage 1 writes START and END as -1 and -2
        return START if v == -1 else END if v == -2 else v
    different = [i for i, (a, c) in enumerate(zip(arcs, cols))
                 if a != (vertex(c[0]), vertex(c[1]), c[2], sorted(c[4])) or a[3] != sorted(a[3])]
    require(not different, 'arcs differ, first at position %d' % (different[0] if different else -1))
    kinds = {'block': sum(1 for a in arcs if a[0] < N and N <= a[1] < 2*N),
             'triple': sum(1 for a in arcs if N <= a[0] < 2*N and a[1] < N),
             'start': sum(1 for a in arcs if a[0] == START), 'end': sum(1 for a in arcs if a[1] == END)}
    require(sum(kinds.values()) == len(arcs), 'an arc of the Lean sources is of no kind')
    report['arcs'] = {'compared': len(arcs), 'lean_files': files, 'kinds': kinds,
                      'first': list(arcs[0][:3]) + [arcs[0][3]]}
    # Tables and cut.
    tables, cut = lean_tables(lean)
    for name, file, scale in (('d0', 'data/chain-07/inputs/block_cert_18616.tsv.gz', 1),
                              ('d1', 'data/chain-07/certs/face_ipm_q1e8.tsv.gz', 10**8)):
        potential, price = kit_table(kit/file)
        require(tables[name]['potential'] == potential, name + ': potentials differ')
        require(tables[name]['price'] == price, name + ': prices differ')
        require(tables[name]['scale'] == scale, name + ': scale differs')
        report[name] = {'potentials_compared': len(potential), 'prices_compared': len(price), 'scale': scale,
                        'file': file}
    members = json.loads((kit/'data/frame-cut.json').read_text())
    require(len(cut) == 2*N + 2 and [v for v, flag in enumerate(cut) if flag] == members, 'the set U differs')
    report['cut'] = {'vertices': len(cut), 'in_U': len(members)}
    # Witness.
    word, chunks = lean_word(lean)
    supplied = (kit/'data/chain-07/witnesses/w18614.txt').read_text().splitlines()[0]
    require(word == supplied and len(word) == 18614, 'the witness differs')
    report['witness'] = {'length': len(word), 'chunks': chunks,
                         'sha256': hashlib.sha256(word.encode()).hexdigest()}
    report['status'] = 'PASS'
    target.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report))


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, KeyError, IndexError) as ex:
        print('FAIL: ' + str(ex), file=sys.stderr)
        sys.exit(1)
