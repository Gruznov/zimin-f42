#!/usr/bin/env python3
"""Second implementation of the finite facts of the manuscript, written from its
definitions (paper/main.tex, Appendix A).  Python 3 standard library only, exact
integer arithmetic, no asserts for mathematical conditions (safe under -O).

It recomputes, from the definitions alone: the tree of Z3-free binary words, the
types (factor-minimal Z3-instances), g, tail, kappa, the transition triples, the
loops and CL sets, all block walks and the catalogue (keys with maximal internal
advance), the 139834 columns, the reduced costs of both potential tables and their
Phi values, the affordable set A, the unreachable set U, and the obstruction.  It compares the reconstructed catalogue with the supplied file and checks the
supplied cut. When an accepted-route output is supplied, it directly compares all
arc endpoints, weights, label sets and D0 reduced costs, and the cut. Other
intermediate structures and the D* inequalities are recomputed and checked, but
are not all directly compared between implementations. Finally it checks the
witness by the distance criterion: each label's first and last starts differ by
at most the length of that label.

Usage: paper_check.py SOURCE_DIR OUTPUT_DIR [--accepted-run DIR]
Exit status 0 only if every check passed; otherwise a message and status 1.
This is a methodically separate implementation produced in the same AI-assisted
workflow after reading the accepted programs; it is not a blind or external review.
"""
import argparse
import gzip
import hashlib
import json
import sys
import time
from collections import deque
from pathlib import Path


class Failure(Exception):
    pass


def need(ok, message):
    if not ok:
        raise Failure(message)


# ---------------------------------------------------------------- instances
def has_short_border_z2(u):
    """u is a Z2-instance: some border of length a>=1 with 2a<|u|."""
    n = len(u)
    return any(u[:a] == u[n-a:] for a in range(1, (n-1)//2+1))


def is_z3(u):
    """u is a Z3-instance: some border of length a>=3 with 2a<|u| that is a Z2-instance."""
    n = len(u)
    return any(u[:a] == u[n-a:] and has_short_border_z2(u[:a]) for a in range(3, (n-1)//2+1))


def shortest_z3_suffix(v):
    for n in range(7, len(v)+1):
        if is_z3(v[len(v)-n:]):
            return v[len(v)-n:]
    return None


def is_factor_minimal_z3(z):
    if not is_z3(z):
        return False
    n = len(z)
    for a in range(n):
        for b in range(a+7, n+1):
            if (a, b) != (0, n) and is_z3(z[a:b]):
                return False
    return True


# ------------------------------------------------------------------- tree
def build_tree():
    free = ['']
    leaves = []
    todo = ['']
    while todo:
        u = todo.pop()
        need(len(u) < 65, 'depth guard reached; refusing to truncate the tree')
        for x in '01':
            v = u + x
            z = shortest_z3_suffix(v)
            if z is None:
                free.append(v)
                todo.append(v)
            else:
                leaves.append((v, z))
    return free, leaves


def periods(z):
    n = len(z)
    return {d for d in range(1, n) if all(z[i] == z[i+d] for i in range(n-d))}


def kappa(z):
    n = len(z)
    rel = periods(z) | {n}
    adj = [{b for b in range(n+1) if b != a and abs(a-b) in rel} for a in range(n+1)]

    def best_clique(cands, size):
        best = size
        for v in sorted(cands):
            best = max(best, best_clique(cands & adj[v] & {w for w in cands if w > v}, size+1))
        return best
    return best_clique(adj[0], 1)


def finite_base():
    free, leaves = build_tree()
    types = sorted({z for _, z in leaves})
    index = {z: i for i, z in enumerate(types)}
    n = len(types)
    for z in types:
        need(is_factor_minimal_z3(z), 'type is not factor-minimal: ' + z)
    h = max(len(u) for u in free)
    g = [0]*n
    for b, z in leaves:
        g[index[z]] = max(g[index[z]], len(b)-len(z)+1)
    longest = {}
    for u in free:
        longest[u] = len(u)
    for u in sorted(free, key=len, reverse=True):
        if u:
            longest[u[:-1]] = max(longest[u[:-1]], longest[u])
    tail = [longest[z[1:]] for z in types]
    kap = [kappa(z) for z in types]
    by_tail = {}
    for i, z in enumerate(types):
        by_tail.setdefault(z[1:], []).append(i)
    triples = set()
    for b, z in leaves:
        q = index[z]
        lam = len(b)-len(z)+1
        for k in range(1, len(b)):
            for p in by_tail.get(b[:k], []):
                triples.add((p, q, lam))
    return dict(free=free, leaves=leaves, types=types, index=index, n=n, h=h, g=g, tail=tail,
                kappa=kap, triples=triples)


# ------------------------------------------------------- occurrences, chains
def occurrences(V, types, index, lengths):
    """All occurrences of types in V as (end, start, type index), 1-based positions, sorted by end."""
    out = []
    tset = set(types)
    for s in range(1, len(V)+1):
        for L in lengths:
            if s+L-1 > len(V):
                break
            w = V[s-1:s-1+L]
            if w in tset:
                out.append((s+L-1, s, index[w]))
    out.sort()
    return out


def chain(V, q0, occ):
    """Links (q, s, e, type) of V starting the scan at position q0 (Lemma: next link via occurrences)."""
    q = q0
    links = []
    pos = 0
    while True:
        while pos < len(occ) and occ[pos][1] < q:
            pos += 1
        if pos >= len(occ):
            return links
        e, s, t = occ[pos]
        links.append((q, s, e, t))
        q = s+1


def z4_free_by_distances(V, types, index, lengths):
    first = {}
    last = {}
    for e, s, t in occurrences(V, types, index, lengths):
        first.setdefault(t, s)
        last[t] = s
    return all(last[t]-first[t] <= len(types[t]) for t in first)


def loops(M):
    types, index, n = M['types'], M['index'], M['n']
    lengths = sorted({len(z) for z in types})
    LOOP = {}
    CL = [[] for _ in range(n)]
    count_pairs = 0
    for i, z in enumerate(types):
        for d in sorted(periods(z) | {len(z)}):
            count_pairs += 1
            Y = z[:d] + z
            need(Y[d:d+len(z)] == z and Y[:len(z)] == z, 'loop word does not carry z twice')
            if not z4_free_by_distances(Y, types, index, lengths):
                continue
            occ = occurrences(Y, types, index, lengths)
            p = i
            steps = []
            closed = False
            for q, s, e, t in chain(Y, 2, occ):
                steps.append((p, t, s-q+1))
                need((p, t, s-q+1) in M['triples'], 'loop triple outside the transition triples')
                if s == d+1:
                    need(t == i and e == len(Y), 'last loop link is not z')
                    closed = True
                    break
                if s > d+1:
                    break
                p = t
            if not closed:
                continue
            need(sum(l for _, _, l in steps) == d, 'loop advances do not sum to d')
            LOOP[i, d] = tuple(steps)
            if all(t != i for _, t, _ in steps[:-1]):
                CL[i].append((d, tuple((t, l, 1 if k == len(steps)-1 else 0)
                                      for k, (_, t, l) in enumerate(steps))))
    return LOOP, CL, count_pairs


# ------------------------------------------------------------- block walks
def roles(w, rho, f, CL, kap):
    """Yield (new_queue, is_open, d) for the allowed roles from A(w, rho, f).
    Queue elements are (target, advance, flag); the source is implicit."""
    if any(t == w and fl for t, _, fl in rho):
        return
    pos = [k for k, (t, _, _) in enumerate(rho) if t == w]
    if not pos:
        yield rho, False, 0
    if f and kap[w] == 2:
        return
    for d, L in CL[w]:
        if pos and pos[0] != len(L)-1:
            continue
        m = min(len(rho), len(L))
        if any(rho[k][:2] != L[k][:2] for k in range(m)):
            continue
        merged = tuple((rho[k][0], rho[k][1], rho[k][2] | L[k][2]) for k in range(m))
        merged += rho[m:] if len(rho) > len(L) else L[m:]
        yield merged, True, d


def enumerate_walks(M, CL):
    n, kap, types = M['n'], M['kappa'], M['types']
    catalogue = {}
    stats = {'walks': 0, 'max_links': 0}
    counters = {}   # type -> [visits, finals, opens, distance]
    stack = []

    def arrival_ok(t, flag):
        v = counters.get(t, [0, 0, 0, 0])[0]
        return (not flag and v == 0) or (flag and 0 < v < kap[t])

    def dfs(w, flag, rho, total, entry):
        for sigma, is_open, d in roles(w, rho, flag, CL, kap):
            c = counters.get(w, [0, 0, 0, 0])
            if (not is_open) and c[1] >= 1:
                continue
            if is_open and (c[2] >= kap[w]-1 or (kap[w] > 2 and c[3]+d > len(types[w]))):
                continue
            saved = list(c)
            counters[w] = [c[0]+1, c[1]+(0 if is_open else 1), c[2]+(1 if is_open else 0),
                           c[3]+(d if is_open else 0)]
            stack.append(w)
            if not sigma:
                key = (entry, w, tuple(sorted(counters)))
                catalogue[key] = max(catalogue.get(key, -1), total)
                stats['walks'] += 1
                stats['max_links'] = max(stats['max_links'], len(stack))
            else:
                q, lam, phi = sigma[0]
                if arrival_ok(q, phi):
                    dfs(q, phi, sigma[1:], total+lam, entry)
            stack.pop()
            if saved[0]:
                counters[w] = saved
            else:
                del counters[w]

    for t in range(n):
        dfs(t, 0, (), 0, t)
    return catalogue, stats


# ---------------------------------------------------------------- columns
def build_columns(M, catalogue):
    n = M['n']
    cols = []
    for e, x, ts in sorted(catalogue):
        cols.append(('block', e, n+x, catalogue[e, x, ts], ts))
    for p, q, lam in sorted(M['triples']):
        cols.append(('triple', n+p, q, lam, ()))
    for t in range(n):
        cols.append(('start', -1, t, M['g'][t], ()))
    for t in range(n):
        cols.append(('end', n+t, -2, M['tail'][t], ()))
    return cols


def read_table(path, n):
    table = {'IN': {}, 'OUT': {}, 'PACK': {}, 'MU': {}, 'NU': {}}
    for line in gzip.open(path, 'rt', encoding='utf-8'):
        if not line.strip() or line.startswith('#'):
            continue
        parts = line.split()
        need(len(parts) == 3 and parts[0] in table, 'bad table line: ' + line.strip())
        key, val = int(parts[1]), int(parts[2])
        need(key not in table[parts[0]], 'duplicate table entry')
        table[parts[0]][key] = val
    for tag in ('IN', 'OUT', 'PACK'):
        need(set(table[tag]) == set(range(n)), 'table group incomplete: ' + tag)
    need(set(table['MU']) == {0} and set(table['NU']) == {0}, 'scalars missing')
    need(all(v >= 0 for v in table['PACK'].values()), 'negative type price')
    return table


def reduced_costs(cols, n, D, Q):
    need(isinstance(Q, int) and Q > 0, 'scale must be a positive integer')
    need(all(isinstance(v, int) and v >= 0 for v in D['PACK'].values()), 'negative type price')
    r = []
    for kind, a, b, c, ts in cols:
        if kind == 'block':
            v = -D['IN'][a] + D['OUT'][b-n] + sum(D['PACK'][t] for t in ts)
        elif kind == 'triple':
            v = D['IN'][b] - D['OUT'][a-n]
        elif kind == 'start':
            v = D['IN'][b] + D['MU'][0]
        else:
            v = -D['OUT'][a-n] + D['NU'][0]
        r.append(v - Q*c)
    phi = D['MU'][0] + D['NU'][0] + sum(D['PACK'].values()) + sum(max(-x, 0) for x in r)
    return phi, r


def unreachable_set(cols, n, allowed):
    adj = {}
    for j in allowed:
        adj.setdefault(cols[j][1], []).append(cols[j][2])
    seen = {-1}
    todo = deque([-1])
    while todo:
        a = todo.popleft()
        for b in adj.get(a, ()):
            if b not in seen:
                seen.add(b)
                todo.append(b)
    return set(range(2*n)) - seen



def obstruction(cols, n, s0, w0, ss, budget0, budgets, Q, phis):
    """The decisive finite fact: in_{0^7} is unreachable from START by doubly affordable columns,
    and column 0 is forced by the first table.  Raises Failure if the obstruction does not hold."""
    need(w0[0] > budget0, 'column 0 is not forced by the first table')
    A = {j for j in range(len(cols)) if s0[j] <= budget0 and ss[j] <= budgets}
    U = unreachable_set(cols, n, A)
    need(cols[0][1] in U, 'in_{0^7} is reachable by affordable columns: no obstruction')
    entering = [j for j in range(len(cols)) if cols[j][2] in U and cols[j][1] not in U]
    need(not any(j in A for j in entering), 'an affordable column enters U')
    ent_s0 = [j for j in entering if s0[j] <= budget0]
    ent_ss = [j for j in entering if ss[j] <= budgets]
    need(ent_s0, 'no entering column affordable under the first table (unexpected)')
    least = min(ss[j] for j in ent_s0)
    need(least > budgets, 'no strict gap')
    rep = dict(affordable=len(A), U=len(U), entering=len(entering), entering_s0_le_1=len(ent_s0),
               entering_sstar_affordable=len(ent_ss), entering_both=len([j for j in entering if j in A]),
               min_sstar_among_s0_le_1=least, margin=least-budgets,
               conditional_bound_numerator=phis-least, conditional_bound_denominator=Q)
    return rep, U


def controls(cols, n, s0, w0, ss, r0, D0, Ds, Q, phis, catalogue, types, index, lengths, word):
    """Mathematical negative controls: each mutation must be rejected by a mathematical check."""
    results = []

    def expect_failure(label, call):
        try:
            call()
        except Failure as ex:
            results.append({'control': label, 'rejected': str(ex)})
            return
        raise Failure('mutation was not rejected: ' + label)
    phi0 = 18616
    expect_failure('second table replaced by the first (scale 1)',
                   lambda: obstruction(cols, n, s0, w0, s0, 1, 1, 1, phi0))
    budgets = phis-Q*18615
    U = unreachable_set(cols, n, {k for k in range(len(cols)) if s0[k] <= 1 and ss[k] <= budgets})
    cheapest = min((ss[j], j) for j in range(len(cols))
                   if cols[j][2] in U and cols[j][1] not in U and s0[j] <= 1)[1]
    lowered = list(ss)
    lowered[cheapest] = budgets
    expect_failure('cheapest entering column made affordable under the second table',
                   lambda: obstruction(cols, n, s0, w0, lowered, 1, budgets, Q, phis))
    unforced = list(w0)
    unforced[0] = 0
    expect_failure('omission price of column 0 set to zero',
                   lambda: obstruction(cols, n, s0, unforced, ss, 1, budgets, Q, phis))
    bad = {k: dict(v) for k, v in Ds.items()}
    bad['PACK'][0] = -1
    expect_failure('negative type price in the second table', lambda: reduced_costs(cols, n, bad, Q))
    expect_failure('zero scale', lambda: reduced_costs(cols, n, Ds, 0))
    expect_failure('witness extended by 0^15',
                   lambda: need(z4_free_by_distances(word + '0'*15, types, index, lengths), 'extended witness contains Z4'))
    expect_failure('witness with a dropped last letter re-reported as length 18614',
                   lambda: need(len(word[:-1]) == 18614, 'witness length is not 18614'))
    return results

# ------------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source', type=Path)
    ap.add_argument('output', type=Path)
    ap.add_argument('--accepted-run', type=Path, default=None)
    args = ap.parse_args()
    src, out = args.source.resolve(), args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()
    report = {}

    M = finite_base()
    n = M['n']
    report['tree'] = dict(free_words=len(M['free']), h=M['h'], leaves=len(M['leaves']), types=n,
                          type_lengths=[min(map(len, M['types'])), max(map(len, M['types']))],
                          triples=len(M['triples']), max_g=max(M['g']),
                          kappa_histogram={str(k): M['kappa'].count(k) for k in sorted(set(M['kappa']))})
    need(M['h'] == 28 and len(M['free']) == 77381 and len(M['leaves']) == 77382 and n == 3502,
         'tree numbers differ from the manuscript')
    need(len(M['triples']) == 77016, 'number of transition triples differs')
    need(M['types'][0] == '0000000', 'type 0 is not 0^7')
    print('PAPER-CHECK tree', json.dumps(report['tree']), flush=True)

    LOOP, CL, pairs = loops(M)
    report['loops'] = dict(candidate_pairs=pairs, defined_loops=len(LOOP), cl_total=sum(map(len, CL)))
    need(pairs == 11366 and len(LOOP) == 11366, 'loop counts differ from the manuscript')
    print('PAPER-CHECK loops', json.dumps(report['loops']), flush=True)

    catalogue, stats = enumerate_walks(M, CL)
    report['walks'] = dict(stats, keys=len(catalogue))
    need(stats['walks'] == 57052 and len(catalogue) == 55814 and stats['max_links'] == 20,
         'block walk counts differ from the manuscript')
    supplied = {}
    for line in gzip.open(src/'data/chain-04/inputs/blocks_catalog.tsv.gz', 'rt'):
        if not line.strip() or line.startswith('#'):
            continue
        e, x, lam, links, ts = line.split()
        key = (int(e), int(x), tuple(int(v) for v in ts.split(',')))
        need(key not in supplied, 'duplicate catalogue key in file')
        supplied[key] = int(lam)
    need(supplied == catalogue, 'recomputed catalogue differs from blocks_catalog.tsv.gz')
    print('PAPER-CHECK catalogue', json.dumps(report['walks']), flush=True)

    cols = build_columns(M, catalogue)
    need(len(cols) == 139834, 'column count differs')
    need(cols[0][0] == 'block' and cols[0][1] == 0 and cols[0][2] == n and cols[0][4] == (0,) and cols[0][3] == 7,
         'column 0 is not the block (0^7,0^7,{0^7}) of weight 7')
    D0 = read_table(src/'data/chain-07/inputs/block_cert_18616.tsv.gz', n)
    Ds = read_table(src/'data/chain-07/certs/face_ipm_q1e8.tsv.gz', n)
    Q = 10**8
    phi0, r0 = reduced_costs(cols, n, D0, 1)
    phis, rs = reduced_costs(cols, n, Ds, Q)
    need(phi0 == 18616, 'Phi(D0) is not 18616')
    need(phis == 1861600000083, 'Phi_Q(D*) is not 1861600000083')
    w0 = [max(-x, 0) for x in r0]
    s0 = [max(x, 0) for x in r0]
    ss = [max(x, 0) for x in rs]
    need(w0[0] == 25, 'omission price of column 0 under D0 is not 25')
    report['tables'] = dict(phi0=phi0, mu0=D0['MU'][0], nu0=D0['NU'][0], pack0=sum(D0['PACK'].values()),
                            w0_sum=sum(w0), w0_positive=sum(1 for x in w0 if x > 0),
                            phi_star=phis, Q=Q, w0_column0=w0[0])
    print('PAPER-CHECK tables', json.dumps(report['tables']), flush=True)

    budget0, budgets = phi0 - 18615, phis - Q*18615
    need(budget0 == 1 and budgets == 100000083, 'budgets differ')
    report['obstruction'], U = obstruction(cols, n, s0, w0, ss, budget0, budgets, Q, phis)
    need(report['obstruction']['affordable'] == 50565 and report['obstruction']['U'] == 2608
         and report['obstruction']['entering'] == 14586 and report['obstruction']['entering_s0_le_1'] == 1024
         and report['obstruction']['entering_sstar_affordable'] == 78
         and report['obstruction']['min_sstar_among_s0_le_1'] == 100126431,
         'obstruction numbers differ from the manuscript')
    Ulist = sorted(U)
    (out/'frame-cut.json').write_text(json.dumps(Ulist, separators=(',', ':')))
    report['obstruction']['U_sha256'] = hashlib.sha256(json.dumps(Ulist, separators=(',', ':')).encode()).hexdigest()
    cuts = json.loads(gzip.decompress((src/'data/chain-07/proofs/F1_frame/cuts.json.gz').read_bytes()))
    need(len(cuts) == 1 and cuts[0][0] == 'enter' and cuts[0][1] == 0 and sorted(cuts[0][2]) == Ulist,
         'supplied cut (cuts.json.gz) differs from the recomputed set U')
    print('PAPER-CHECK obstruction', json.dumps(report['obstruction']), flush=True)

    if args.accepted_run is not None:
        acc = json.loads(gzip.decompress((args.accepted_run/'column_data.json.gz').read_bytes()))
        need(acc['n'] == n and len(acc['columns']) == len(cols), 'accepted route: column count differs')
        for j, (ac, c) in enumerate(zip(acc['columns'], cols)):
            need(ac[0] == c[1] and ac[1] == c[2] and ac[2] == c[3] and tuple(ac[4]) == c[4] and ac[3] == r0[j],
                 'accepted route: column %d differs' % j)
        accU = json.loads((args.accepted_run/'frame-cut.json').read_text())
        need(sorted(accU) == Ulist, 'accepted route: cut differs')
        report['accepted_route_comparison'] = 'all 139834 columns, D0 reduced costs and the set U agree'
        print('PAPER-CHECK accepted-route comparison PASS', flush=True)

    word = (src/'data/chain-07/witnesses/w18614.txt').read_text().splitlines()[0]
    need(len(word) == 18614 and set(word) <= {'0', '1'}, 'witness format')
    need(hashlib.sha256(word.encode()).hexdigest() == 'b8bb0e845c8669b9fb7e9bceb87fcd35ce3ed5c5d63f4a6fedd6086889f27404',
         'witness bytes differ')
    lengths = sorted({len(z) for z in M['types']})
    occ = occurrences(word, M['types'], M['index'], lengths)
    first, last = {}, {}
    for e, s, t in occ:
        first.setdefault(t, s)
        last[t] = s
    need(all(last[t]-first[t] <= len(M['types'][t]) for t in first), 'witness violates the distance criterion')
    links = chain(word, 1, occ)
    need(len(links) == len(occ), 'some type occurrence is not a link')
    lastlink = {t: i for i, (_, _, _, t) in enumerate(links)}
    blocks, a, frontier = [], 0, -1
    for i, (q, s, e, t) in enumerate(links):
        frontier = max(frontier, lastlink[t])
        if i == frontier:
            key = (links[a][3], t, tuple(sorted({v[3] for v in links[a:i+1]})))
            need(key in catalogue, 'a block of the witness is not in the catalogue')
            need(sum(l[1]-l[0]+1 for l in links[a+1:i+1]) <= catalogue[key], 'block advance exceeds catalogue')
            blocks.append(key)
            a = i+1
    value = M['g'][blocks[0][0]] + sum(catalogue[k] for k in blocks) + M['tail'][blocks[-1][1]]
    # free transitions between blocks
    starts = []
    a, frontier = 0, -1
    for i, (q, s, e, t) in enumerate(links):
        frontier = max(frontier, lastlink[t])
        if i == frontier:
            starts.append(a)
            a = i+1
    for b in range(1, len(blocks)):
        q, s, e, t = links[starts[b]]
        need((blocks[b-1][1], blocks[b][0], s-q+1) in M['triples'], 'free transition not a transition triple')
        value += s-q+1
    report['witness'] = dict(length=len(word), minimal_occurrences=len(occ), links=len(links),
                             blocks=len(blocks), block_path_value=value, loss_D0=phi0-value,
                             has_0_14=('0'*14 in word), has_1_14=('1'*14 in word))
    need(value >= len(word), 'block path value below the word length')
    print('PAPER-CHECK witness', json.dumps(report['witness']), flush=True)

    lengths = sorted({len(z) for z in M['types']})
    report['controls'] = controls(cols, n, s0, w0, ss, r0, D0, Ds, Q, phis, catalogue, M['types'], M['index'], lengths, word)
    need(len(report['controls']) == 7, 'control count')
    print('PAPER-CHECK controls', json.dumps(report['controls']), flush=True)
    report['wall_seconds'] = time.monotonic()-t0
    report['status'] = 'PASS'
    (out/'paper-check.json').write_text(json.dumps(report, indent=2)+'\n')
    print('PAPER-CHECK PASS: all finite facts of the manuscript recomputed from its definitions', flush=True)


if __name__ == '__main__':
    try:
        main()
    except (Failure, OSError, ValueError, KeyError, TypeError, IndexError) as ex:
        print('PAPER-CHECK FAIL: ' + str(ex), file=sys.stderr)
        sys.exit(1)
