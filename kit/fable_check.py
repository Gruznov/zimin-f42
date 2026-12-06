#!/usr/bin/env python3
"""Third enumeration and check of the descriptive numbers of the paper.

Written by Claude Fable 5.2 from the definitions of paper/main.tex (Version 2.4).  It is a
SEPARATELY WRITTEN implementation, NOT A BLIND one: its author had read the two earlier
checking programs of the kit before writing it.  It shares no code with them and does not
import them.  Python 3 standard library only, exact integers; no mathematical condition is
expressed as an assert, so `python3 -O` disables nothing.

What it does, in this order:
  A. sanity of the instance lemmas on short words (literal ABACABA against the recursive
     form; the short-border type recurrence against brute force);
  B. the tree of Z3-free binary words, the labels, g, tail, kappa and the transition triples;
  C. every loop word Y_d(z): Z4-free factor by factor, loop defined by the literal scan,
     and the first-return distances Ret(z) with their description by sums of two periods;
  D. the two examples 0^14 and (01)^7: scan, J, the complete queue table, automaton replay;
  E. THE FULL THIRD ENUMERATION of block walks from all 3502 entry labels and the comparison
     of the WHOLE map  key -> maximal internal advance  with the supplied catalogue (missing
     keys, extra keys and differing values are each a failure), followed by targeted
     negative controls on that comparison;
  F. the witness: distance criterion, literal scan, blocks, block statistics;
  G. both potential tables on the 139834 arcs, the cut U and the loss of the witness path;
  H. a counterexample search on real words: blocks of random Z4-free words and of ALL
     Z4-free words of length 20 against the supplied catalogue.
Every number of the manuscript that this program is responsible for (see NUMBERS_MAP.md)
is recomputed and compared with the value printed in the manuscript.

Usage: fable_check.py SOURCE_DIR CUT_JSON OUTPUT_DIR [--catalogue FILE]
  SOURCE_DIR   the directory of the kit;
  CUT_JSON     the supplied set U (`data/frame-cut.json`);
  OUTPUT_DIR   receives fable-check.json;
  --catalogue  read the supplied catalogue from FILE instead of the pinned one (used only
               to demonstrate that a corrupted file is rejected).
Exit status 0 only if every check passed; otherwise a message on stderr and status 1.
"""
import argparse
import gzip
import hashlib
import itertools
import json
import random
import sys
import time
from functools import lru_cache
from pathlib import Path

WITNESS_SHA = 'b8bb0e845c8669b9fb7e9bceb87fcd35ce3ed5c5d63f4a6fedd6086889f27404'


class Failure(Exception):
    pass


def need(ok, message):
    if not ok:
        raise Failure(message)


def say(tag, data):
    print('FABLE-CHECK ' + tag + ' ' + json.dumps(data, sort_keys=True), flush=True)


# ================================================================ instances
def literal_z3(u):
    """u = ABACABA with A, B, C non-empty, by the literal definition."""
    n = len(u)
    for a in range(1, n):
        A = u[:a]
        for b in range(1, n):
            if 2*a + b >= n:
                break
            if u[a+b:2*a+b] != A:
                continue
            x = u[:2*a+b]                          # x = ABA
            if n - 2*len(x) >= 1 and u[n-len(x):] == x:
                return True
    return False


def literal_z2(u):
    n = len(u)
    return any(u[:a] == u[n-a:] for a in range(1, n) if 2*a < n)


@lru_cache(None)
def brute_type(u):
    """Largest n with u a Z_n-instance, by 'Z_{n+1}-instance = v c v, c non-empty'."""
    if not u:
        return 0
    best = 1
    for a in range(1, (len(u)-1)//2 + 1):
        if u[:a] == u[len(u)-a:]:
            best = max(best, 1 + brute_type(u[:a]))
    return best


def prefix_types(u):
    """Zimin types of all prefixes of u (index = prefix length), by the type recurrence:
    type(u) = 1 + type(longest short border of u)."""
    n = len(u)
    bord = [0]*(n+1)
    typ = [0]*(n+1)
    bord[0] = -1
    if n:
        typ[1] = 1
    t = 0
    s = 0
    for i in range(2, n+1):
        c = u[i-1]
        while t >= 0 and u[t] != c:
            t = bord[t]
        t += 1
        bord[i] = t
        while s >= 0 and (2*(s+1) >= i or u[s] != c):
            s = bord[s]
        s += 1
        typ[i] = 1 + typ[s]
    return typ


def max_factor_type(u):
    return max((max(prefix_types(u[i:])) for i in range(len(u))), default=0)


def shortest_z3_suffix(v):
    """Shortest suffix of v that is a Z3-instance (instances are closed under reversal)."""
    ty = prefix_types(v[::-1])
    for k in range(7, len(v)+1):
        if ty[k] >= 3:
            return v[len(v)-k:]
    return None


def periods(z):
    return [d for d in range(1, len(z)) if z[d:] == z[:len(z)-d]]


def complement(z):
    return z.translate(str.maketrans('01', '10'))


def section_a():
    count = 0
    for n in range(0, 14):
        for bits in itertools.product('01', repeat=n):
            u = ''.join(bits)
            ty = prefix_types(u)
            need(all(ty[k] == brute_type(u[:k]) for k in range(n+1)), 'type recurrence vs brute force: ' + u)
            need((brute_type(u) >= 3) == literal_z3(u), 'recursive form vs literal ABACABA: ' + u)
            need((brute_type(u) >= 2) == literal_z2(u), 'Z2 form: ' + u)
            count += 1
    rng = random.Random(20261109)
    for _ in range(300):
        u = ''.join(rng.choice('01') for _ in range(rng.randint(14, 60)))
        ty = prefix_types(u)
        need(all(ty[k] == brute_type(u[:k]) for k in range(len(u)+1)), 'type recurrence vs brute force (random)')
        count += 1
    need(max_factor_type('0'*14) == 3 and max_factor_type('0'*15) == 4, 'unary words of length 14 and 15')
    return dict(words=count, note='all binary words of length <= 13 and 300 random words of length 14..60')


# ===================================================================== tree
class Base:
    """The finite objects of Sections 3 and 4 of the manuscript."""


def section_b():
    M = Base()
    free = ['']
    boundary = []
    stack = ['']
    while stack:
        u = stack.pop()
        need(len(u) < 65, 'depth guard reached; refusing to truncate the tree')
        for x in '01':
            v = u + x
            z = shortest_z3_suffix(v)
            if z is None:
                free.append(v)
                stack.append(v)
            else:
                boundary.append((v, z))
    M.free, M.boundary = free, boundary
    M.labels = sorted({z for _, z in boundary})
    M.idx = {z: i for i, z in enumerate(M.labels)}
    M.n = len(M.labels)
    M.labelset = set(M.labels)
    M.lens = sorted({len(z) for z in M.labels})
    M.h = max(map(len, free))
    for z in M.labels:
        need(brute_type(z) == 3, 'label of type other than 3: ' + z)
        need(max_factor_type(z[1:]) <= 2 and max_factor_type(z[:-1]) <= 2, 'label is not factor-minimal: ' + z)
    need(all(complement(z) in M.labelset for z in M.labels), 'labels are not closed under complement')

    def kappa(z):
        D = set(periods(z)) | {len(z)}
        best = 1

        def grow(clique, cand):
            nonlocal best
            best = max(best, len(clique))
            for i, v in enumerate(cand):
                if all(abs(v-w) in D for w in clique):
                    grow(clique + [v], cand[i+1:])
        grow([0], list(range(1, len(z)+1)))
        return best

    M.g = [0]*M.n
    for B, z in boundary:
        M.g[M.idx[z]] = max(M.g[M.idx[z]], len(B) - len(z) + 1)
    deep = {u: len(u) for u in free}
    for u in sorted(free, key=len, reverse=True):
        if u:
            deep[u[:-1]] = max(deep[u[:-1]], deep[u])
    M.tail = [deep[z[1:]] for z in M.labels]
    M.kap = [kappa(z) for z in M.labels]
    M.triples = set()
    for B, z in boundary:
        lam = len(B) - len(z) + 1
        for k in range(6, len(B)):
            for first in '01':
                y = first + B[:k]
                if y in M.labelset:
                    M.triples.add((M.idx[y], M.idx[z], lam))
    hist = {}
    for k in M.kap:
        hist[k] = hist.get(k, 0) + 1
    M.kappa_hist = hist
    return M


# ============================================================ scan, occurrences
def scan(V, q0=1):
    """Links (p, s, e) of the scan of V started at position q0 (1-based), by the literal
    definition: the least end e such that V[p..e] contains a Z3-instance; the instance met
    is the shortest Z3-suffix of V[p..e].  Returns (links, final restart position)."""
    N = len(V)
    p = q0
    links = []
    while True:
        found = None
        for e in range(p + 6, N + 1):
            z = shortest_z3_suffix(V[p-1:e])
            if z is not None:
                found = (e - len(z) + 1, e)
                break
        if found is None:
            return links, p
        s, e = found
        links.append((p, s, e))
        p = s + 1


def occurrences(M, V):
    """All occurrences (start, end, label index) of labels in V, 1-based."""
    occ = []
    for s in range(1, len(V)+1):
        for L in M.lens:
            if s + L - 1 > len(V):
                break
            w = V[s-1:s-1+L]
            if w in M.labelset:
                occ.append((s, s+L-1, M.idx[w]))
    return occ


def block_structure(M, V):
    links, pend = scan(V, 1)
    lab = [M.idx[V[s-1:e]] for _, s, e in links]
    r = len(links)
    nxt = [None]*r
    prv = [None]*r
    last = {}
    for m in range(r):
        if lab[m] in last:
            prv[m] = last[lab[m]]
            nxt[last[lab[m]]] = m
        last[lab[m]] = m
    J = []
    cur = -1
    for m in range(r):
        cur = max(cur, m, nxt[m] if nxt[m] is not None else m)
        J.append(cur)
    cuts = [m for m in range(r) if J[m] == m]
    return links, lab, nxt, prv, J, cuts, pend


# ==================================================================== loops
def section_c(M):
    M.LOOP = {}
    M.RET = [[] for _ in range(M.n)]          # per label: list of (d, flagged loop)
    pairs = 0
    longest = 0
    for i, z in enumerate(M.labels):
        per = periods(z)
        perset = set(per)
        for d in per + [len(z)]:
            pairs += 1
            Y = z[:d] + z
            need(Y[:len(z)] == z and Y[d:] == z, 'loop word does not carry z twice')
            need(max_factor_type(Y) <= 3, 'a loop word contains Z4: %s, d=%d' % (z, d))
            links, _ = scan(Y, 2)
            steps = []
            p = i
            closed = False
            for q, s, e in links:
                t = M.idx[Y[s-1:e]]
                need((p, t, s-q+1) in M.triples, 'loop triple is not a transition triple')
                steps.append((t, s-q+1))
                if s == d + 1:
                    need(t == i and e == len(Y), 'closing link of a loop is not z')
                    closed = True
                    break
                need(s < d + 1, 'scan of a loop word passed position d+1')
                p = t
            need(closed, 'loop not defined: %s, d=%d' % (z, d))
            need(sum(l for _, l in steps) == d, 'advances of a loop do not sum to d')
            M.LOOP[i, d] = steps
            longest = max(longest, len(steps))
            first_return = all(t != i for t, _ in steps[:-1])
            need(first_return == (not any(d1 in perset and d - d1 in perset for d1 in range(1, d))),
                 'first-return distances are not the non-sums of two periods: %s, d=%d' % (z, d))
            if first_return:
                M.RET[i].append((d, tuple((t, l, 1 if k == len(steps)-1 else 0)
                                          for k, (t, l) in enumerate(steps))))
    return dict(pairs=pairs, first_return_pairs=sum(map(len, M.RET)), longest_loop=longest,
                all_loop_words_Z4_free=True, all_loops_defined=True,
                first_return_iff_not_sum_of_two_periods=True)


# ================================================================ automaton
def roles(M, w, rho, f):
    """The roles allowed at Arr(w; rho; f): yields (departure queue, d), d = None for the
    final role.  Queue elements are (target, advance, flag); sources are implicit."""
    hits = [k for k, (t, _, _) in enumerate(rho) if t == w]
    if not hits:
        yield rho, None                                   # final role
    if any(rho[k][2] for k in hits):
        return                                            # (R1)
    if f and M.kap[w] == 2:
        return                                            # (R4)
    for d, L in M.RET[w]:
        m = min(len(rho), len(L))
        if any(rho[k][:2] != L[k][:2] for k in range(m)):
            continue                                      # (R2)
        if hits and hits[0] != len(L) - 1:
            continue                                      # (R3)
        merged = tuple((rho[k][0], rho[k][1], rho[k][2] | L[k][2]) for k in range(m))
        merged += rho[m:] if len(rho) > len(L) else L[m:]
        yield merged, d


def walks_from(M, entry):
    """All block walks with the given entry label.  Returns
    (dict key -> [maximal internal advance, set of lengths of the walks attaining it],
     number of walks, greatest length)."""
    cat = {}
    count = [0]
    longest = [0]
    visits, finals, opens, dist = {}, {}, {}, {}
    depth = [0]

    def arrive(w, f, rho, total):
        v = visits.get(w, 0)
        if (f == 0) != (v == 0) or v >= M.kap[w]:
            return                                        # (W1), (W2)
        for sigma, d in roles(M, w, rho, f):
            if d is None:
                if finals.get(w, 0) >= 1:
                    continue                              # (W3)
            else:
                if opens.get(w, 0) >= M.kap[w] - 1:
                    continue                              # (W4)
                if M.kap[w] > 2 and dist.get(w, 0) + d > len(M.labels[w]):
                    continue                              # (W5); automatic when kappa = 2
            visits[w] = v + 1
            if d is None:
                finals[w] = finals.get(w, 0) + 1
            else:
                opens[w] = opens.get(w, 0) + 1
                dist[w] = dist.get(w, 0) + d
            depth[0] += 1
            if not sigma:
                key = (entry, w, tuple(sorted(visits)))
                cell = cat.get(key)
                if cell is None or total > cell[0]:
                    cat[key] = [total, {depth[0]}]
                elif total == cell[0]:
                    cell[1].add(depth[0])
                count[0] += 1
                longest[0] = max(longest[0], depth[0])
            else:
                t, lam, fl = sigma[0]
                arrive(t, fl, sigma[1:], total + lam)
            depth[0] -= 1
            if d is None:
                finals[w] -= 1
            else:
                opens[w] -= 1
                dist[w] -= d
            if v:
                visits[w] = v
            else:
                del visits[w]

    arrive(entry, 0, (), 0)
    return cat, count[0], longest[0]


# ================================================================= examples
def section_d(M):
    out = {}
    z0 = M.idx['0000000']
    need(z0 == 0, 'the label of index 0 is not 0^7')
    # --- 0^14
    W = '0'*14
    need(max_factor_type(W) == 3, '0^14 is not Z4-free')
    links, lab, nxt, prv, J, cuts, pend = block_structure(M, W)
    need(links == [(i, i, i+6) for i in range(1, 9)] and pend == 9 and set(lab) == {0} and cuts == [7],
         'scan of 0^14')
    need([d for d, _ in M.RET[0]] == [1] and M.LOOP[0, 1] == [(0, 1)], 'Ret(0^7) or Loop(0^7,1)')
    rho, f = (), 0
    repeated_state = 0
    for m in range(8):
        repeated_state += (f == 1 and rho == ())          # the state Arr(0^7; (); 1)
        want = None if nxt[m] is None else links[nxt[m]][1] - links[m][1]
        cands = [sig for sig, d in roles(M, 0, rho, f) if d == want]
        need(len(cands) == 1, '0^14: role not available at link %d' % (m+1))
        sigma = cands[0]
        if m < 7:
            need(want == 1 and sigma == ((0, 1, 1),), '0^14: departure queue at link %d' % (m+1))
            f, rho = sigma[0][2], sigma[1:]
            need(f == 1 and rho == (), '0^14: arrival state after link %d' % (m+1))
        else:
            need(want is None and sigma == (), '0^14: last role')
    need(repeated_state == 7, '0^14: the state Arr(0^7;();1) does not occur seven times')
    out['0^14'] = dict(links=8, advances=[1]*8, tail_length=len(W) - pend + 1, cut_points=[0, 8],
                       capacity=M.kap[0], ret=[d for d, _ in M.RET[0]], arrivals=8,
                       open_roles=7, total_open_distance=7, internal_advance=7,
                       occurrences_of_the_state_Arr_z_empty_1=repeated_state)
    need(out['0^14']['tail_length'] == 6, '0^14: tail length')
    need(M.kap[0] == 8 and len(M.labels[0]) == 7, 'capacity or length of 0^7')
    # --- (01)^7
    W = '01'*7
    a, b = M.idx['0101010'], M.idx['1010101']
    need(max_factor_type(W) == 3, '(01)^7 is not Z4-free')
    links, lab, nxt, prv, J, cuts, pend = block_structure(M, W)
    need(links == [(i, i, i+6) for i in range(1, 9)] and lab == [a, b]*4 and pend == 9, 'scan of (01)^7')
    need([j+1 for j in J] == [3, 4, 5, 6, 7, 8, 8, 8] and cuts == [7], 'J of (01)^7')
    need(M.LOOP[a, 2] == [(b, 1), (a, 1)] and M.LOOP[b, 2] == [(a, 1), (b, 1)], 'Loop(a,2) or Loop(b,2)')
    need(M.kap[a] == 4 and M.kap[b] == 4, 'capacities of a and b')
    name = {a: 'a', b: 'b'}

    def show(q):
        return [name[t] + str(fl) for t, _, fl in q]
    table = []
    rho, f = (), 0
    for m in range(8):
        w = lab[m]
        want = None if nxt[m] is None else links[nxt[m]][1] - links[m][1]
        cands = [sig for sig, d in roles(M, w, rho, f) if d == want]
        need(len(cands) == 1, '(01)^7: role not available at link %d' % (m+1))
        sigma = cands[0]
        table.append([m+1, name[w], f, show(rho), 'final' if want is None else 'open d=%d' % want, show(sigma)])
        if m < 7:
            need(sigma and sigma[0][0] == lab[m+1] and sigma[0][1] == 1, '(01)^7: forced transition')
            f, rho = sigma[0][2], sigma[1:]
        else:
            need(sigma == (), '(01)^7: last departure queue is not empty')
    printed = [[1, 'a', 0, [], 'open d=2', ['b0', 'a1']],
               [2, 'b', 0, ['a1'], 'open d=2', ['a1', 'b1']],
               [3, 'a', 1, ['b1'], 'open d=2', ['b1', 'a1']],
               [4, 'b', 1, ['a1'], 'open d=2', ['a1', 'b1']],
               [5, 'a', 1, ['b1'], 'open d=2', ['b1', 'a1']],
               [6, 'b', 1, ['a1'], 'open d=2', ['a1', 'b1']],
               [7, 'a', 1, ['b1'], 'final', ['b1']],
               [8, 'b', 1, [], 'final', []]]
    need(table == printed, 'queue table of (01)^7 differs from the one printed in the manuscript')
    need(sum(1 for row in table if row[1:4] == ['a', 1, ['b1']]) == 3, 'state Arr(a;(b^1);1) does not occur 3 times')
    out['(01)^7'] = dict(links=8, tail_length=len(W) - pend + 1, occurrences_of_the_state_Arr_a_b1_1=3,
                         J=[j+1 for j in J], queue_table=table, internal_advance=7,
                         periods_a=periods('0101010'), ret_a=[d for d, _ in M.RET[a]],
                         capacity_a=M.kap[a], capacity_b=M.kap[b])
    need([d for d, _ in M.RET[a]] == [2, 7], 'Ret(0101010)')
    return out


def real_block_check(M, supplied, word):
    """Blocks of a real word against a catalogue map: membership and domination."""
    links, lab, nxt, prv, J, cuts, pend = block_structure(M, word)
    lam = [s - p + 1 for p, s, e in links]
    start = 0
    for c in cuts:
        key = (lab[start], lab[c], tuple(sorted(set(lab[start:c+1]))))
        need(key in supplied, 'a block of the real word %s has a key that is not in the catalogue: %r'
             % (word, key))
        inner = sum(lam[start+1:c+1])
        need(inner <= supplied[key], 'a block of the real word %s has internal advance %d above the '
             'catalogue value %d of its key %r' % (word, inner, supplied[key], key))
        start = c + 1


# ======================================================== full enumeration
def read_catalogue(path):
    supplied = {}
    links_column = {}
    for line in gzip.open(path, 'rt', encoding='utf-8'):
        if not line.strip() or line.startswith('#'):
            continue
        parts = line.split()
        need(len(parts) == 5, 'bad catalogue line: ' + line.strip())
        key = (int(parts[0]), int(parts[1]), tuple(int(v) for v in parts[4].split(',')))
        need(key not in supplied, 'duplicate catalogue key in file: %r' % (key,))
        need(list(key[2]) == sorted(set(key[2])), 'label set of a catalogue key is not sorted: %r' % (key,))
        supplied[key] = int(parts[2])
        links_column[key] = int(parts[3])
    return supplied, links_column


def compare_catalogue(enumerated, supplied):
    """THE comparison of the whole map key -> maximal internal advance.  A count of keys, a
    hash or a sample is deliberately not used here: every key and every value is compared."""
    missing = sorted(k for k in enumerated if k not in supplied)
    need(not missing, 'catalogue comparison: %d enumerated key(s) are absent from the supplied '
         'catalogue, first %r' % (len(missing), missing[0] if missing else None))
    extra = sorted(k for k in supplied if k not in enumerated)
    need(not extra, 'catalogue comparison: %d supplied key(s) are not produced by the enumeration, '
         'first %r' % (len(extra), extra[0] if extra else None))
    differing = sorted(k for k in enumerated if enumerated[k] != supplied[k])
    need(not differing, 'catalogue comparison: maximal advance differs for %d key(s), first %r: '
         'enumerated %s, supplied %s' % (len(differing), differing[0] if differing else None,
                                         enumerated[differing[0]] if differing else None,
                                         supplied[differing[0]] if differing else None))
    need(enumerated == supplied, 'catalogue comparison: maps differ')


def section_e(M, catalogue_path):
    full = {}
    total_walks = 0
    longest = 0
    per_entry_keys = []
    for t in range(M.n):
        cat, count, mlen = walks_from(M, t)
        need(all(k[0] == t for k in cat), 'enumeration returned a key with a foreign entry label')
        need(not any(k in full for k in cat), 'the same key was produced from two entry labels')
        full.update(cat)
        total_walks += count
        longest = max(longest, mlen)
        per_entry_keys.append(len(cat))
    enumerated = {k: v[0] for k, v in full.items()}
    supplied, links_column = read_catalogue(catalogue_path)
    # ---- the mandatory mathematical comparison: the whole map
    compare_catalogue(enumerated, supplied)
    # ---- the auxiliary column `links` (not used by the proof): for every key, all block walks
    #      attaining the maximum have the same length, and the column records that length
    bad_links = sorted(k for k in full if full[k][1] != {links_column[k]})
    need(not bad_links, 'the auxiliary column `links` is not the common length of the maximising walks '
         'for %d key(s), first %r' % (len(bad_links), bad_links[0] if bad_links else None))
    several = sum(1 for k in full if len(full[k][1]) > 1)
    label_count_differs = sum(1 for k in full if links_column[k] != len(k[2]))
    j0 = (0, 0, (0,))
    need(enumerated.get(j0) == 7, 'the key (0^7,0^7,{0^7}) does not have maximal advance 7')
    need(full[j0][1] == {8}, 'the maximising walk of (0^7,0^7,{0^7}) does not have 8 arrivals')
    singles = [k for k in enumerated if k[0] == k[1] and k[2] == (k[0],)]
    res = dict(entry_labels=M.n, walks=total_walks, keys=len(enumerated), longest_walk=longest,
               whole_map_compared=True, keys_compared=len(enumerated),
               zero_singleton_keys=sum(1 for k in singles if enumerated[k] == 0),
               singleton_keys=len(singles),
               nonzero_singleton_keys=sorted([M.labels[k[0]], enumerated[k]] for k in singles if enumerated[k]),
               max_label_set=max(len(k[2]) for k in enumerated),
               max_internal_advance=max(enumerated.values()),
               advance_of_unary_key=enumerated[j0],
               entries_with_most_keys=max(per_entry_keys),
               links_column=dict(is_the_common_length_of_all_maximising_walks_for_every_key=True,
                                 keys_with_maximising_walks_of_several_lengths=several,
                                 keys_where_it_differs_from_the_number_of_distinct_labels=label_count_differs),
               enumerated_map_sha256=hashlib.sha256(
                   ''.join('%d\t%d\t%d\t%s\n' % (k[0], k[1], enumerated[k], ','.join(map(str, k[2])))
                           for k in sorted(enumerated)).encode()).hexdigest())
    return enumerated, supplied, res


def negative_controls(M, enumerated, supplied):
    """Targeted corruptions of the supplied catalogue.  Each must be rejected by the
    substantive comparison itself (no manifest, hash or count is consulted)."""
    results = []
    j0 = (0, 0, (0,))
    need(supplied.get(j0) == 7 and enumerated.get(j0) == 7, 'negative controls: unexpected value of the unary key')

    def expect(label, call, fragment):
        try:
            call()
        except Failure as ex:
            need(fragment in str(ex), 'negative control rejected for an unexpected reason (%s): %s'
                 % (label, ex))
            results.append({'control': label, 'rejected_by': str(ex)})
            return
        raise Failure('negative control was NOT rejected: ' + label)

    deleted = dict(supplied)
    del deleted[j0]
    expect('N1a: key (0^7,0^7,{0^7}) deleted from the supplied catalogue -- whole-map comparison',
           lambda: compare_catalogue(enumerated, deleted), 'absent from the supplied catalogue')
    expect('N1b: key (0^7,0^7,{0^7}) deleted -- block of the real word 0^14',
           lambda: real_block_check(M, deleted, '0'*14), 'not in the catalogue')
    lowered = dict(supplied)
    lowered[j0] = 6
    expect('N2a: maximum of (0^7,0^7,{0^7}) lowered from 7 to 6 -- whole-map comparison',
           lambda: compare_catalogue(enumerated, lowered), 'maximal advance differs')
    expect('N2b: maximum of (0^7,0^7,{0^7}) lowered from 7 to 6 -- block of the real word 0^14',
           lambda: real_block_check(M, lowered, '0'*14), 'above the catalogue value 6')
    raised = dict(supplied)
    raised[j0] = 8
    expect('N3: maximum of (0^7,0^7,{0^7}) raised from 7 to 8 -- whole-map comparison',
           lambda: compare_catalogue(enumerated, raised), 'maximal advance differs')
    spurious = next((0, x, (0, x)) for x in range(1, M.n) if (0, x, (0, x)) not in enumerated)
    added = dict(supplied)
    added[spurious] = 1
    expect('N4: a key that no block walk has added to the supplied catalogue -- whole-map comparison',
           lambda: compare_catalogue(enumerated, added), 'not produced by the enumeration')
    # the unmodified table passes the same two checks
    compare_catalogue(enumerated, supplied)
    real_block_check(M, supplied, '0'*14)
    real_block_check(M, supplied, '01'*7)
    return results


# ================================================================== witness
def section_f(M, supplied, src):
    word = (src/'data/chain-07/witnesses/w18614.txt').read_text().splitlines()[0]
    need(len(word) == 18614 and set(word) <= {'0', '1'}, 'witness format')
    need(hashlib.sha256(word.encode()).hexdigest() == WITNESS_SHA, 'witness letters differ')
    occ = occurrences(M, word)
    firsts, lasts = {}, {}
    for s, e, t in occ:
        firsts.setdefault(t, s)
        lasts[t] = s
    need(all(lasts[t] - firsts[t] <= len(M.labels[t]) for t in firsts),
         'the witness violates the distance criterion')
    links, lab, nxt, prv, J, cuts, pend = block_structure(M, word)
    need(sorted((s, e) for _, s, e in links) == sorted((s, e) for s, e, _ in occ),
         'the links of the witness are not exactly its label occurrences')
    r = len(links)
    lam = [s - p + 1 for p, s, e in links]
    tail_len = len(word) - pend + 1
    need(sum(lam) + tail_len == len(word), 'length identity')
    blocks = []
    start = 0
    for c in cuts:
        key = (lab[start], lab[c], tuple(sorted(set(lab[start:c+1]))))
        need(key in supplied, 'a block of the witness is not in the catalogue')
        inner = sum(lam[start+1:c+1])
        need(inner <= supplied[key], 'a block of the witness exceeds its catalogue value')
        blocks.append((key, start, c, inner))
        start = c + 1
    need(start == r, 'the blocks do not partition the links')
    used = [t for key, *_ in blocks for t in key[2]]
    need(len(used) == len(set(used)), 'label sets of the blocks of the witness are not disjoint')
    for k in range(1, len(blocks)):
        need((blocks[k-1][0][1], blocks[k][0][0], lam[blocks[k][1]]) in M.triples,
             'triple between two blocks of the witness is not a transition triple')
    value = (M.g[lab[0]] + sum(supplied[key] for key, *_ in blocks)
             + sum(lam[blocks[k][1]] for k in range(1, len(blocks))) + M.tail[lab[-1]])
    sizes = {}
    for key, st, c, inner in blocks:
        sizes[c-st+1] = sizes.get(c-st+1, 0) + 1
    res = dict(length=len(word), label_occurrences=len(occ), links=r, distinct_labels=len(set(lab)),
               blocks=len(blocks), single_link_blocks=sizes.get(1, 0), largest_block=max(sizes),
               block_size_histogram={str(k): v for k, v in sorted(sizes.items())},
               tail_length=tail_len, tail_bound=M.tail[lab[-1]], first_advance=lam[0],
               first_advance_bound=M.g[lab[0]], path_value=value,
               blocks_at_catalogue_maximum=sum(1 for key, st, c, inner in blocks if inner == supplied[key]),
               most_frequent_label_multiplicity=max(lab.count(t) for t in set(lab)))
    W = dict(word=word, lab=lab, lam=lam, blocks=blocks, used=set(used), value=value)
    return W, res


# ============================================================= certificates
def read_table(path, n):
    T = {'IN': {}, 'OUT': {}, 'PACK': {}, 'MU': {}, 'NU': {}}
    for line in gzip.open(path, 'rt', encoding='utf-8'):
        if not line.strip() or line.startswith('#'):
            continue
        parts = line.split()
        need(len(parts) == 3 and parts[0] in T, 'bad table line: ' + line.strip())
        need(int(parts[1]) not in T[parts[0]], 'duplicate table entry')
        T[parts[0]][int(parts[1])] = int(parts[2])
    for tag in ('IN', 'OUT', 'PACK'):
        need(set(T[tag]) == set(range(n)), 'table group incomplete: ' + tag)
    need(set(T['MU']) == {0} and set(T['NU']) == {0}, 'table scalars')
    need(min(T['PACK'].values()) >= 0, 'negative label price')
    return T


def section_g(M, supplied, W, src, cut_path):
    n = M.n
    arcs = []                      # (tail vertex, head vertex, weight, label set, kind)
    for (e_, x_, ts_) in sorted(supplied):
        arcs.append((e_, n + x_, supplied[e_, x_, ts_], ts_, 'B'))
    for p, q, l in sorted(M.triples):
        arcs.append((n + p, q, l, (), 'T'))
    for t in range(n):
        arcs.append((-1, t, M.g[t], (), 'S'))
    for t in range(n):
        arcs.append((n + t, -2, M.tail[t], (), 'E'))
    need(arcs[0][:4] == (0, n, 7, (0,)), 'the first arc is not j0 = (0^7,0^7,{0^7}) of weight 7')
    kinds = {}
    for a in arcs:
        kinds[a[4]] = kinds.get(a[4], 0) + 1

    def evaluate(D, Q):
        need(isinstance(Q, int) and Q > 0, 'scale must be a positive integer')
        r = []
        for a, b, c, ts, kind in arcs:
            if kind == 'B':
                v = -D['IN'][a] + D['OUT'][b-n] + sum(D['PACK'][t] for t in ts)
            elif kind == 'T':
                v = D['IN'][b] - D['OUT'][a-n]
            elif kind == 'S':
                v = D['IN'][b] + D['MU'][0]
            else:
                v = -D['OUT'][a-n] + D['NU'][0]
            r.append(v - Q*c)
        phi = D['MU'][0] + D['NU'][0] + sum(D['PACK'].values()) + sum(-x for x in r if x < 0)
        return phi, r

    D0 = read_table(src/'data/chain-07/inputs/block_cert_18616.tsv.gz', n)
    Ds = read_table(src/'data/chain-07/certs/face_ipm_q1e8.tsv.gz', n)
    Q = 10**8
    phi0, r0 = evaluate(D0, 1)
    phis, rs = evaluate(Ds, Q)
    V = 18615
    B0, Bs = phi0 - V, phis - Q*V
    e0 = [max(x, 0) for x in r0]
    es = [max(x, 0) for x in rs]
    A = {j for j in range(len(arcs)) if e0[j] <= B0 and es[j] <= Bs}
    U = json.loads(Path(cut_path).read_text())
    need(isinstance(U, list) and len(U) == len(set(U)) and all(type(v) is int and 0 <= v < 2*n for v in U),
         'format of the supplied set U')
    Uset = set(U)
    need(-r0[0] > B0, 'the omission price of j0 under D0 does not exceed the budget')
    need(arcs[0][0] in Uset and -1 not in Uset, 'in(0^7) is not in U, or START is in U')
    entering = [j for j, a in enumerate(arcs) if a[1] in Uset and a[0] not in Uset]
    need(not any(j in A for j in entering), 'an affordable arc enters U')
    adj = {}
    for j in A:
        adj.setdefault(arcs[j][0], []).append(arcs[j][1])
    seen = {-1}
    todo = [-1]
    while todo:
        v = todo.pop()
        for w in adj.get(v, ()):
            if w not in seen:
                seen.add(w)
                todo.append(w)
    need(set(range(2*n)) - seen == Uset, 'the supplied U is not the set of all unreachable vertices')
    ent0 = [j for j in entering if e0[j] <= B0]
    ents = [j for j in entering if es[j] <= Bs]
    least = min(es[j] for j in ent0)
    need(least > Bs, 'no strict gap')
    # ---- the path of the witness under both tables
    lab, lam, blocks = W['lab'], W['lam'], W['blocks']
    key_arc = {(a[0], a[1], a[3]): j for j, a in enumerate(arcs) if a[4] == 'B'}
    triple_arc = {(a[0]-n, a[1], a[2]): j for j, a in enumerate(arcs) if a[4] == 'T'}
    nb, nt = kinds['B'], kinds['T']
    onpath = [nb + nt + lab[0]]
    for k, (key, st, c, inner) in enumerate(blocks):
        if k:
            onpath.append(triple_arc[(blocks[k-1][0][1], key[0], lam[st])])
        onpath.append(key_arc[(key[0], n + key[1], key[2])])
    onpath.append(nb + nt + n + lab[-1])
    need(len(onpath) == len(set(onpath)), 'an arc is repeated on the path of the witness')
    need(arcs[onpath[0]][0] == -1 and arcs[onpath[-1]][1] == -2
         and all(arcs[onpath[i]][1] == arcs[onpath[i+1]][0] for i in range(len(onpath)-1)),
         'the arcs of the witness do not form a path from START to END')
    need(sum(arcs[j][2] for j in onpath) == W['value'], 'value of the path of the witness')
    on = set(onpath)
    losses = []
    for D, r_, phi, q_ in ((D0, r0, phi0, 1), (Ds, rs, phis, Q)):
        unused = sum(D['PACK'][t] for t in range(n) if t not in W['used'])
        omitted = sum(-x for j, x in enumerate(r_) if x < 0 and j not in on)
        excess = sum(x for j, x in enumerate(r_) if x > 0 and j in on)
        need(unused + omitted + excess == phi - q_*W['value'], 'loss identity on the path of the witness')
        losses.append(dict(unused_label_prices=unused, omission_prices_of_unused_arcs=omitted,
                           excess_on_path=excess, total=unused + omitted + excess))
    cross = [j for j in onpath if arcs[j][1] in Uset and arcs[j][0] not in Uset]
    res = dict(vertices=2*n + 2, label_vertices=2*n, arcs=len(arcs), block_arcs=kinds['B'],
               triple_arcs=kinds['T'], start_arcs=kinds['S'], end_arcs=kinds['E'],
               phi0=phi0, phi0_parts=[D0['MU'][0], D0['NU'][0], sum(D0['PACK'].values()),
                                      sum(-x for x in r0 if x < 0)],
               mu_star=Ds['MU'][0], nu_star=Ds['NU'][0], Q=Q, phi_star=phis,
               phi_star_minus_18616Q=phis - 18616*Q, budget0=B0, budget_star=Bs,
               omission_price_j0=-r0[0], affordable=len(A), U=len(U), entering=len(entering),
               entering_within_budget0=len(ent0), entering_within_budget_star=len(ents),
               entering_within_both=sum(1 for j in entering if j in A),
               least_excess_star=least, margin=least - Bs,
               bound_numerator=phis - least,
               witness_loss0=losses[0]['total'], witness_loss_star=losses[1]['total'],
               witness_loss_star_minus_2Q=losses[1]['total'] - 2*Q,
               witness_loss_parts=losses, witness_path_arcs=len(onpath),
               witness_crossings=len(cross),
               witness_crossing_excess0=[e0[j] for j in cross],
               witness_crossing_excess_star=[es[j] for j in cross])
    return res


# ============================================== real words against the catalogue
def section_h(M, supplied):
    """A counterexample search for 'every block of every Z4-free word is in the catalogue and
    is dominated by its entry'.  Z4-freeness is maintained exactly by the criterion of spaced
    occurrences: a label may not recur at distance greater than its length."""
    seenkeys = set()

    def last_label(w):
        m = len(w)
        for L in M.lens:
            if L > m:
                return None
            cand = ''.join(w[m-L:])
            if cand in M.labelset:
                return (m-L+1, m, M.idx[cand])
        return None

    def check(V, occ_list, literal):
        occ_list = sorted(occ_list, key=lambda o: o[1])
        links = []
        p = 1
        for s, e, t in occ_list:
            need(s >= p, 'a label occurrence does not follow the scan')
            links.append((p, s, e))
            p = s + 1
        if literal:
            lit, pend = scan(V, 1)
            need(lit == links and pend == p, 'literal scan differs from the list of label occurrences')
        if not links:
            need(len(V) <= 28, 'a word without links is longer than 28')
            return (0, 0, 0, 0)
        lab = [t for s, e, t in occ_list]
        lam = [s - q + 1 for q, s, e in links]
        r = len(links)
        last = {}
        for m in range(r):
            last[lab[m]] = m
        need(lam[0] <= M.g[lab[0]] and len(V) - p + 1 <= M.tail[lab[-1]], 'first advance or tail bound')
        blocks = attained = biggest = 0
        start = 0
        front = -1
        val = M.g[lab[0]] + M.tail[lab[-1]]
        for m in range(r):
            front = max(front, last[lab[m]])
            if m == front:
                key = (lab[start], lab[m], tuple(sorted(set(lab[start:m+1]))))
                need(key in supplied, 'COUNTEREXAMPLE: block key not in the catalogue; word ' + V)
                inner = sum(lam[start+1:m+1])
                need(inner <= supplied[key], 'COUNTEREXAMPLE: block advance above the catalogue; word ' + V)
                if start:
                    need((lab[start-1], lab[start], lam[start]) in M.triples, 'triple between blocks not in T')
                    val += lam[start]
                val += supplied[key]
                blocks += 1
                attained += inner == supplied[key]
                biggest = max(biggest, m - start + 1)
                seenkeys.add(key)
                start = m + 1
        need(len(V) <= val <= 18614, 'path value outside [|W|, 18614]')
        return (blocks, attained, biggest, r)

    def grow(rng, maxlen):
        w = []
        first = {}
        occ_list = []
        period = rng.randint(1, 9)
        bias = rng.choice((0.0, 0.5, 0.8, 0.95))
        seed = [rng.choice('01') for _ in range(period)]
        while len(w) < maxlen:
            if len(w) < period:
                pref = seed[len(w)]
            elif rng.random() < bias:
                pref = w[len(w)-period]
            else:
                pref = rng.choice('01')
            placed = False
            for x in (pref, '1' if pref == '0' else '0'):
                w.append(x)
                hit = last_label(w)
                if hit is not None and hit[2] in first and hit[0] - first[hit[2]] > len(M.labels[hit[2]]):
                    w.pop()
                    continue
                if hit is not None:
                    first.setdefault(hit[2], hit[0])
                    occ_list.append(hit)
                placed = True
                break
            if not placed:
                break
        return ''.join(w), occ_list

    rng = random.Random(4026)
    CAPS = (60, 150, 400, 1500)
    words = blocks = attained = biggest = links = longest = letters = 0
    for trial in range(6000):
        V, occ_list = grow(rng, rng.choice(CAPS))
        st = check(V, occ_list, literal=(trial < 150))
        words += 1
        blocks += st[0]
        attained += st[1]
        biggest = max(biggest, st[2])
        links += st[3]
        longest = max(longest, len(V))
        letters += len(V)
    exhaustive = [0, 0]
    DEPTH = 20

    def dfs(w, first, occ_list):
        if len(w) == DEPTH:
            st = check(''.join(w), occ_list, literal=False)
            exhaustive[0] += 1
            exhaustive[1] += st[0]
            return
        for x in '01':
            w.append(x)
            hit = last_label(w)
            ok = True
            added = False
            if hit is not None:
                if hit[2] in first and hit[0] - first[hit[2]] > len(M.labels[hit[2]]):
                    ok = False
                elif hit[2] not in first:
                    first[hit[2]] = hit[0]
                    added = True
            if ok:
                if hit is not None:
                    occ_list.append(hit)
                dfs(w, first, occ_list)
                if hit is not None:
                    occ_list.pop()
            if added:
                del first[hit[2]]
            w.pop()

    dfs([], {}, [])
    return dict(random_words=words, random_letters=letters, longest_random_word=longest, random_links=links,
                random_blocks=blocks, random_blocks_attaining_catalogue_value=attained,
                largest_random_block=biggest, distinct_catalogue_keys_met=len(seenkeys),
                literal_scan_crosschecked_on_first=150, random_length_caps=list(CAPS),
                exhaustive_length=DEPTH, exhaustive_words=exhaustive[0], exhaustive_blocks=exhaustive[1],
                counterexamples=0,
                note='random-word counts depend on the Python version of the random module; '
                     'they are reported, not compared')


# ============================================== numbers printed in the manuscript
PAPER_NUMBERS = {
    # Finite fact (the tree) and Section 1.2
    'tree.free_words': 77381, 'tree.height': 28, 'tree.f_3_2': 29, 'tree.boundary_words': 77382,
    'tree.labels': 3502, 'tree.label_length_min': 7, 'tree.label_length_max': 25,
    'tree.labels_beginning_with_0': 1751,
    'intro.rytter_shur_bound_with_7882': 236489, 'intro.rytter_shur_bound_with_3502': 105089,
    # Finite fact (label data and triples)
    'labels.capacity_8': ['0000000', '1111111'],
    'labels.capacity_4': ['0101010', '010010010', '0110110110', '011001100110',
                          '1010101', '101101101', '1001001001', '100110011001'],
    'labels.capacity_2_count': 3492, 'labels.capacity_sum': 7032, 'labels.max_g': 22,
    'labels.triples': 77016,
    # Finite fact (loops) and the remark on first-return distances
    'loops.pairs': 11366, 'loops.first_return_pairs': 11338,
    'loops.ret_0000000': [1], 'loops.ret_0101010': [2, 7],
    # Finite fact (catalogue) and the sentence after it
    'catalogue.walks': 57052, 'catalogue.keys': 55814, 'catalogue.longest_walk': 20,
    'catalogue.advance_of_unary_key': 7, 'catalogue.zero_singleton_keys': 3500,
    'catalogue.max_label_set': 16, 'catalogue.max_internal_advance': 81,
    # Block graph
    'graph.vertices': 7006, 'graph.label_vertices': 7004, 'graph.arcs': 139834,
    'graph.block_arcs': 55814, 'graph.triple_arcs': 77016, 'graph.start_arcs': 3502, 'graph.end_arcs': 3502,
    # Finite fact (the certificates), the remark on the two tables, Appendix B
    'certs.phi0': 18616, 'certs.phi0_parts': [38, 0, 18006, 572],
    'certs.mu_star': 3800000000, 'certs.nu_star': 0, 'certs.Q': 100000000,
    'certs.phi_star': 1861600000083, 'certs.phi_star_minus_18616Q': 83,
    'certs.budget0': 1, 'certs.budget_star': 100000083, 'certs.omission_price_j0': 25,
    'certs.affordable': 50565, 'certs.U': 2608, 'certs.entering': 14586,
    'certs.entering_within_budget0': 1024, 'certs.entering_within_budget_star': 78,
    'certs.entering_within_both': 0, 'certs.least_excess_star': 100126431, 'certs.margin': 126348,
    'certs.bound_numerator': 1861499873652,
    # Remark (the witness seen through the reduction)
    'witness.length': 18614, 'witness.links': 4694, 'witness.distinct_labels': 3013,
    'witness.tail_length': 23, 'witness.tail_bound': 23, 'witness.first_advance': 12,
    'witness.first_advance_bound': 12, 'witness.blocks': 1379, 'witness.single_link_blocks': 975,
    'witness.largest_block': 12, 'witness.path_value': 18614, 'witness.blocks_at_catalogue_maximum': 1379,
    'witness.loss0': 2, 'witness.loss_star_minus_2Q': 83, 'witness.crossings': 1,
    'witness.crossing_excess0': [1], 'witness.crossing_excess_star': [100126431],
}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('source', type=Path)
    ap.add_argument('cut', type=Path)
    ap.add_argument('output', type=Path)
    ap.add_argument('--catalogue', type=Path, default=None)
    args = ap.parse_args()
    src = args.source.resolve()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    catalogue_path = (args.catalogue.resolve() if args.catalogue is not None
                      else src/'data/chain-04/inputs/blocks_catalog.tsv.gz')
    t0 = time.monotonic()
    R = {'program': 'fable_check.py', 'kind': 'separately written, not blind',
         'catalogue_file': 'pinned' if args.catalogue is None else 'alternative (--catalogue)'}

    R['A_short_words'] = section_a()
    say('A', R['A_short_words'])

    M = section_b()
    kap4 = [z for z, k in zip(M.labels, M.kap) if k == 4]
    kap8 = [z for z, k in zip(M.labels, M.kap) if k == 8]
    R['B_tree'] = dict(free_words=len(M.free), height=M.h, boundary_words=len(M.boundary), labels=M.n,
                       label_lengths=[M.lens[0], M.lens[-1]],
                       labels_beginning_with_0=sum(1 for z in M.labels if z[0] == '0'),
                       triples=len(M.triples), max_g=max(M.g),
                       kappa_histogram={str(k): v for k, v in sorted(M.kappa_hist.items())},
                       capacity_4=kap4, capacity_8=kap8, capacity_sum=sum(M.kap))
    say('B', R['B_tree'])

    R['C_loops'] = section_c(M)
    R['C_loops']['ret_0000000'] = [d for d, _ in M.RET[M.idx['0000000']]]
    R['C_loops']['ret_0101010'] = [d for d, _ in M.RET[M.idx['0101010']]]
    say('C', R['C_loops'])

    R['D_examples'] = section_d(M)
    say('D', {k: {kk: vv for kk, vv in v.items() if kk != 'queue_table'} for k, v in R['D_examples'].items()})

    enumerated, supplied, R['E_catalogue'] = section_e(M, catalogue_path)
    say('E', R['E_catalogue'])
    R['E_negative_controls'] = negative_controls(M, enumerated, supplied)
    need(len(R['E_negative_controls']) == 6, 'number of negative controls')
    say('E-negatives', R['E_negative_controls'])

    W, R['F_witness'] = section_f(M, supplied, src)
    say('F', R['F_witness'])

    R['G_certificates'] = section_g(M, supplied, W, src, args.cut)
    say('G', R['G_certificates'])

    R['H_real_words'] = section_h(M, supplied)
    say('H', R['H_real_words'])

    B, C, E, F, G = R['B_tree'], R['C_loops'], R['E_catalogue'], R['F_witness'], R['G_certificates']
    comp = lambda zs: sorted(zs, key=lambda z: (z[0], len(z)))       # 0-words by length, then complements
    numbers = {
        'tree.free_words': B['free_words'], 'tree.height': B['height'], 'tree.f_3_2': B['height'] + 1,
        'tree.boundary_words': B['boundary_words'], 'tree.labels': B['labels'],
        'tree.label_length_min': B['label_lengths'][0], 'tree.label_length_max': B['label_lengths'][1],
        'tree.labels_beginning_with_0': B['labels_beginning_with_0'],
        'intro.rytter_shur_bound_with_7882': (B['height'] + 2)*7882 + B['height'] + 1,
        'intro.rytter_shur_bound_with_3502': (B['height'] + 2)*B['labels'] + B['height'] + 1,
        'labels.capacity_8': B['capacity_8'], 'labels.capacity_4': comp(B['capacity_4']),
        'labels.capacity_2_count': M.kappa_hist.get(2, 0), 'labels.capacity_sum': B['capacity_sum'],
        'labels.max_g': B['max_g'], 'labels.triples': B['triples'],
        'loops.pairs': C['pairs'], 'loops.first_return_pairs': C['first_return_pairs'],
        'loops.ret_0000000': C['ret_0000000'], 'loops.ret_0101010': C['ret_0101010'],
        'catalogue.walks': E['walks'], 'catalogue.keys': E['keys'], 'catalogue.longest_walk': E['longest_walk'],
        'catalogue.advance_of_unary_key': E['advance_of_unary_key'],
        'catalogue.zero_singleton_keys': E['zero_singleton_keys'],
        'catalogue.max_label_set': E['max_label_set'],
        'catalogue.max_internal_advance': E['max_internal_advance'],
        'graph.vertices': G['vertices'], 'graph.label_vertices': G['label_vertices'], 'graph.arcs': G['arcs'],
        'graph.block_arcs': G['block_arcs'], 'graph.triple_arcs': G['triple_arcs'],
        'graph.start_arcs': G['start_arcs'], 'graph.end_arcs': G['end_arcs'],
        'certs.phi0': G['phi0'], 'certs.phi0_parts': G['phi0_parts'], 'certs.mu_star': G['mu_star'],
        'certs.nu_star': G['nu_star'], 'certs.Q': G['Q'], 'certs.phi_star': G['phi_star'],
        'certs.phi_star_minus_18616Q': G['phi_star_minus_18616Q'], 'certs.budget0': G['budget0'],
        'certs.budget_star': G['budget_star'], 'certs.omission_price_j0': G['omission_price_j0'],
        'certs.affordable': G['affordable'], 'certs.U': G['U'], 'certs.entering': G['entering'],
        'certs.entering_within_budget0': G['entering_within_budget0'],
        'certs.entering_within_budget_star': G['entering_within_budget_star'],
        'certs.entering_within_both': G['entering_within_both'],
        'certs.least_excess_star': G['least_excess_star'], 'certs.margin': G['margin'],
        'certs.bound_numerator': G['bound_numerator'],
        'witness.length': F['length'], 'witness.links': F['links'],
        'witness.distinct_labels': F['distinct_labels'], 'witness.tail_length': F['tail_length'],
        'witness.tail_bound': F['tail_bound'], 'witness.first_advance': F['first_advance'],
        'witness.first_advance_bound': F['first_advance_bound'], 'witness.blocks': F['blocks'],
        'witness.single_link_blocks': F['single_link_blocks'], 'witness.largest_block': F['largest_block'],
        'witness.path_value': F['path_value'],
        'witness.blocks_at_catalogue_maximum': F['blocks_at_catalogue_maximum'],
        'witness.loss0': G['witness_loss0'], 'witness.loss_star_minus_2Q': G['witness_loss_star_minus_2Q'],
        'witness.crossings': G['witness_crossings'], 'witness.crossing_excess0': G['witness_crossing_excess0'],
        'witness.crossing_excess_star': G['witness_crossing_excess_star'],
    }
    need(set(numbers) == set(PAPER_NUMBERS), 'internal: list of manuscript numbers is incomplete')
    for name in sorted(PAPER_NUMBERS):
        need(numbers[name] == PAPER_NUMBERS[name], 'number of the manuscript not reproduced: %s is %r, '
             'the manuscript prints %r' % (name, numbers[name], PAPER_NUMBERS[name]))
    R['numbers'] = numbers
    R['numbers_checked'] = len(numbers)
    R['wall_seconds'] = round(time.monotonic() - t0, 2)
    R['status'] = 'PASS'
    (out/'fable-check.json').write_text(json.dumps(R, indent=1, sort_keys=True) + '\n')
    print('FABLE-CHECK PASS: third enumeration over all %d entry labels agrees with the supplied catalogue '
          'on the whole map of %d keys; %d negative controls rejected; %d manuscript numbers reproduced'
          % (M.n, len(enumerated), len(R['E_negative_controls']), len(numbers)), flush=True)


if __name__ == '__main__':
    try:
        main()
    except (Failure, OSError, ValueError, KeyError, TypeError, IndexError, StopIteration) as ex:
        print('FABLE-CHECK FAIL: ' + str(ex), file=sys.stderr)
        sys.exit(1)
