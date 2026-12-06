#!/usr/bin/env python3
"""Exact checks of the two small examples added to the second manuscript.

Standalone standard-library program.  It uses direct recursive border tests, not
any supplied catalogue or proof checker.  These checks certify the displayed
examples, not the universal lemmas of the paper.
"""
from functools import lru_cache
from itertools import combinations
import json
import sys


def need(ok, message):
    if not ok:
        raise ValueError(message)


@lru_cache(None)
def instance(rank, word):
    if rank == 1:
        return bool(word)
    if len(word) < (1 << rank) - 1:
        return False
    return any(word[:a] == word[-a:] and instance(rank - 1, word[:a])
               for a in range(1, (len(word) - 1) // 2 + 1))


def free(rank, word):
    return not any(instance(rank, word[a:b]) for a in range(len(word))
                   for b in range(a + 1, len(word) + 1))


def shortest_suffix(word):
    return next((word[-k:] for k in range(7, len(word) + 1)
                 if instance(3, word[-k:])), None)


def chain(word, q=1):
    rows = []
    while q <= len(word):
        found = None
        for e in range(q, len(word) + 1):
            z = shortest_suffix(word[q - 1:e])
            if z is not None:
                found = e, z
                break
        if found is None:
            break
        e, z = found
        s = e - len(z) + 1
        rows.append({'q': q, 's': s, 'e': e, 'label': z, 'advance': s - q + 1})
        q = s + 1
    return rows, word[q - 1:]


def capacity(z):
    n = len(z)
    periods = {d for d in range(1, n) if z[d:] == z[:-d]} | {n}
    return max(len(c) + 1 for k in range(n + 1) for c in combinations(range(1, n + 1), k)
               if all(abs(a - b) in periods for a, b in combinations((0,) + c, 2)))


def minimal_occurrences(word):
    out = []
    for a in range(len(word)):
        for b in range(a + 7, len(word) + 1):
            u = word[a:b]
            if not instance(3, u):
                continue
            if any(instance(3, u[c:d]) for c in range(len(u))
                   for d in range(c + 7, len(u) + 1) if (c, d) != (0, len(u))):
                continue
            out.append((a + 1, b, u))
    return sorted(out, key=lambda x: x[1])


def check(word, expected_labels, expected_J):
    rows, tail = chain(word)
    n = len(rows)
    need(free(4, word), 'example contains Z4')
    need(n == 8 and len(word) == 14, 'example length or link count')
    need([r['label'] for r in rows] == expected_labels, 'wrong label sequence')
    need(all((r['q'], r['s'], r['e'], r['advance']) == (i, i, i + 6, 1)
             for i, r in enumerate(rows, 1)), 'wrong scan data')
    need(len(tail) == 6 and sum(r['advance'] for r in rows) + len(tail) == 14,
         'wrong length accounting')
    need([(r['s'], r['e'], r['label']) for r in rows] == minimal_occurrences(word),
         'chain does not list all minimal occurrences')
    labels = [None] + expected_labels
    prev, nxt = {}, {}
    for i in range(1, n + 1):
        p = [k for k in range(1, i) if labels[k] == labels[i]]
        q = [k for k in range(i + 1, n + 1) if labels[k] == labels[i]]
        if p:
            prev[i] = p[-1]
        if q:
            nxt[i] = q[0]
    J = [0] + [max([m] + [nxt[i] for i in range(1, m + 1) if i in nxt])
               for m in range(1, n + 1)]
    need(J[1:] == expected_J, 'wrong pending horizon')
    need([m for m in range(n + 1) if J[m] == m] == [0, 8], 'wrong cut points')
    def queue(m, stop, seen):
        return [(labels[k - 1], labels[k], 1, int(k in prev and prev[k] <= seen))
                for k in range(m + 1, stop + 1)]
    states = []
    for m in range(1, n + 1):
        rho, sigma = queue(m, J[m - 1], m - 1), queue(m, J[m], m)
        f = int(m in prev)
        z = labels[m]
        if m in nxt:
            j = nxt[m]
            d = rows[j - 1]['s'] - rows[m - 1]['s']
            Y = z[:d] + z
            local, _ = chain(Y, q=2)
            stop = next(i for i, r in enumerate(local) if r['s'] == d + 1)
            local = local[:stop + 1]
            loop = []
            p = z
            for i, r in enumerate(local):
                loop.append((p, r['label'], r['advance'], int(i == len(local) - 1)))
                p = r['label']
            need(not any(t[1] == z and t[3] for t in rho), 'open condition (i)')
            common = min(len(rho), len(loop))
            need(all(rho[i][:3] == loop[i][:3] for i in range(common)), 'open condition (ii)')
            where = [i + 1 for i, t in enumerate(rho) if t[1] == z]
            need(not where or where[0] == len(loop), 'open condition (iii)')
            need(not (f and capacity(z) == 2), 'open condition (iv)')
            merged = [rho[i][:3] + (rho[i][3] | loop[i][3],) for i in range(common)]
            merged += (rho if len(rho) > len(loop) else loop)[common:]
            need(merged == sigma, 'queue merge does not recover departure queue')
        else:
            need(not any(t[1] == z for t in rho) and rho == sigma, 'final role')
        states.append({'link': m, 'label': z, 'arrival_flag': f,
                       'arrival': [[t[1], t[3]] for t in rho],
                       'departure': [[t[1], t[3]] for t in sigma]})
    need(sum(r['advance'] for r in rows[1:]) == 7, 'internal block weight')
    return {'word': word, 'length': len(word), 'Z4_free': True, 'links': rows,
            'tail': tail, 'horizon': J[1:], 'cut_points': [0, 8], 'states': states,
            'capacities': {z: capacity(z) for z in set(expected_labels)},
            'internal_advance': 7}


def main():
    a, b = '0101010', '1010101'
    unary = check('0' * 14, ['0' * 7] * 8, [2, 3, 4, 5, 6, 7, 8, 8])
    alternate = check('01' * 7, [a, b] * 4, [3, 4, 5, 6, 7, 8, 8, 8])
    need(unary['capacities'] == {'0000000': 8}, 'unary capacity')
    need(alternate['capacities'] == {a: 4, b: 4}, 'alternating capacities')
    expected = {1: (0, [], [[b, 0], [a, 1]]),
                2: (0, [[a, 1]], [[a, 1], [b, 1]]),
                3: (1, [[b, 1]], [[b, 1], [a, 1]]),
                7: (1, [[b, 1]], [[b, 1]]), 8: (1, [], [])}
    for i, (flag, arrival, departure) in expected.items():
        row = alternate['states'][i - 1]
        need((row['arrival_flag'], row['arrival'], row['departure']) == (flag, arrival, departure),
             'displayed queue table differs at link ' + str(i))
    need(instance(4, '0' * 15) and not free(4, '0' * 15), 'positive Z4 control')
    # A wrong horizon must not be silently accepted, including under python -O.
    rejected = False
    try:
        check('01' * 7, [a, b] * 4, [3, 3, 5, 6, 7, 8, 8, 8])
    except ValueError:
        rejected = True
    need(rejected, 'wrong example horizon was accepted')
    print(json.dumps({'status': 'PASS', 'examples': [unary, alternate],
                      'controls': ['0^15 contains Z4', 'wrong horizon rejected']}, indent=2))


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError, KeyError, StopIteration) as exc:
        print('FAIL OR INCOMPLETE: ' + str(exc), file=sys.stderr)
        sys.exit(1)
