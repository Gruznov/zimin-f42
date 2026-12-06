#!/usr/bin/env python3
"""First implementation, part 3: verify the final obstruction WITHOUT CNF/SAT/LRAT.
Reuse only the enumeration of part 2 (independent_block_audit.py, itself using the
finite builder of part 1). No other mathematical program is imported.
Usage: python independent_cut.py REPOSITORY OUTPUT_DIRECTORY
"""
import collections
import copy
import gzip
import hashlib
import json
from pathlib import Path
import runpy
import sys
import time


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_potential(path, n):
    p = {tag: {} for tag in ('IN', 'OUT', 'PACK', 'MU', 'NU')}
    for line in gzip.open(path, 'rt', encoding='utf-8'):
        if not line.strip() or line.startswith('#'):
            continue
        fields = line.split()
        require(len(fields) == 3 and fields[0] in p, 'bad potential row')
        tag, key, val = fields
        key, val = int(key), int(val)
        require(key not in p[tag], 'duplicate potential key')
        p[tag][key] = val
    for tag in ('IN', 'OUT', 'PACK'):
        require(set(p[tag]) == set(range(n)), 'missing/extra potential key')
    for tag in ('MU', 'NU'):
        require(set(p[tag]) == {0}, 'scalar key')
    require(all(v >= 0 for v in p['PACK'].values()), 'negative packing price')
    return p


def evaluate(cols, n, p, scale):
    require(type(scale) is int and scale > 0, 'invalid scale')
    require(all(type(v) is int and v >= 0 for v in p['PACK'].values()), 'invalid PACK')
    r = []
    for a, b, length, _old_residual, types in cols:
        if a == -1:
            v = p['MU'][0] + p['IN'][b]
        elif b == -2:
            v = p['NU'][0] - p['OUT'][a-n]
        elif a < n:
            require(n <= b < 2*n, 'block endpoints')
            v = -p['IN'][a] + p['OUT'][b-n] + sum(p['PACK'][t] for t in types)
        else:
            require(0 <= b < n, 'free endpoints')
            v = p['IN'][b] - p['OUT'][a-n]
        r.append(v-scale*length)
    phi = p['MU'][0] + p['NU'][0] + sum(p['PACK'].values()) + sum(max(-v, 0) for v in r)
    return phi, r


def obstruction(cols, n, phi0, r0, phi1, r1, scale, threshold, cut=None, mandatory=0, extra_candidates=()):
    """All terms of either loss identity are nonnegative, checked by evaluate.
    If value >= threshold, every selected residual is at most its loss budget.
    An omitted column with -r0 > budget0 is impossible.  A mandatory tail in
    a set without an admissible entering arc contradicts a START-to-END path.
    """
    e0, e1 = phi0-threshold, phi1-scale*threshold
    require(e0 >= 0 and e1 >= 0, 'use direct bound instead of cut')
    allow = {j for j in range(len(cols)) if max(r0[j], 0) <= e0 and max(r1[j], 0) <= e1}
    allow.update(extra_candidates)  # used ONLY by negative tests below
    if cut is None:
        adjacency = collections.defaultdict(list)
        for j in allow:
            a, b = cols[j][:2]
            adjacency[a].append(b)
        seen, todo = {-1}, [-1]
        while todo:
            a = todo.pop()
            for b in adjacency[a]:
                if b not in seen:
                    seen.add(b); todo.append(b)
        cut = set(range(2*n))-seen
    else:
        require(all(type(v) is int and 0 <= v < 2*n for v in cut), 'invalid cut vertex')
        require(len(set(cut)) == len(cut), 'duplicate cut vertex')
        cut = set(cut)
    require(type(mandatory) is int and 0 <= mandatory < len(cols), 'invalid mandatory column')
    require(-r0[mandatory] > e0, 'chosen column is not forced by first bound')
    require(cols[mandatory][0] in cut, 'forced tail is outside cut')
    entering = [j for j,c in enumerate(cols) if c[1] in cut and c[0] not in cut]
    surviving = [j for j in entering if j in allow]
    require(not surviving, 'admissible arc enters cut: '+str(surviving[:4]))
    affordable0 = [j for j in entering if max(r0[j],0) <= e0]
    require(affordable0, 'different simpler cut needs separate reporting')
    least = min((max(r1[j],0),j) for j in affordable0)
    require(least[0] > e1, 'no strict second-price gap')
    bound_num = phi1-least[0]
    return {'threshold':threshold,'first_budget':e0,'second_scaled_budget':e1,
            'candidate_columns':len(allow),'unreachable_count':len(cut),
            'entering_all':len(entering),'entering_first_affordable':len(affordable0),
            'entering_both_affordable':len(surviving),'forced_column':mandatory,
            'forced_omission_price':-r0[mandatory],
            'minimum_second_price':least[0],'minimum_second_price_column':least[1],
            'strict_gap_scaled':least[0]-e1,'conditional_value_bound_numerator':bound_num,
            'conditional_value_bound_denominator':scale,'conditional_integer_value_bound':bound_num//scale,
            'global_integer_value_bound':max(threshold-1,bound_num//scale)}, cut


def main():
    start = time.monotonic()
    repo, out = (Path(s).resolve() for s in sys.argv[1:3]); out.mkdir(parents=True, exist_ok=True)
    argv = sys.argv[:]
    sys.argv = ['independent_block_audit.py',str(repo),str(out/'base-replay')]
    g = runpy.run_path(str(repo/'first/independent_block_audit.py'))
    sys.argv = argv
    cols, n = g['cols'], g['n']; root = repo/'data/chain-07'
    p0 = read_potential(root/'inputs/block_cert_18616.tsv.gz',n)
    p1 = read_potential(root/'certs/face_ipm_q1e8.tsv.gz',n)
    Q = 10**8
    phi0, r0 = evaluate(cols,n,p0,1); phi1, r1 = evaluate(cols,n,p1,Q)
    require(phi0 == 18616 and phi1 == 1861600000083,'published certificate values differ')
    require(r0 == [c[3] for c in cols], 'first residual reconstruction mismatch')
    records = {}
    for name, threshold in [('frame',18615),('F0',18616)]:
        result, U = obstruction(cols,n,phi0,r0,phi1,r1,Q,threshold)
        proofdir = 'F1_frame' if name=='frame' else 'F0'
        supplied = json.loads(gzip.decompress((root/'proofs'/proofdir/'cuts.json.gz').read_bytes()))
        require(len(supplied)==1 and supplied[0][0]=='enter' and supplied[0][1]==0, 'cut record format')
        require(set(supplied[0][2])==U and len(supplied[0][2])==len(U),'supplied cut differs from independent reachability')
        check, _ = obstruction(cols,n,phi0,r0,phi1,r1,Q,threshold,cut=supplied[0][2])
        require(result==check,'direct cut versus reachability')
        result['cut_sha256'] = hashlib.sha256(json.dumps(sorted(U),separators=(',',':')).encode()).hexdigest()
        records[name] = result
        (out/(name+'-cut.json')).write_text(json.dumps(sorted(U)))
        print('INDEPENDENT NO-SAT CUT PASS',name,json.dumps(result),flush=True)
    U = set(json.loads((out/'frame-cut.json').read_text()))
    # Demonstrate the one-partial-certificate descriptions leave entry possibilities.
    boundary = [j for j,c in enumerate(cols) if c[1] in U and c[0] not in U]
    controls = {'first_only_affordable_entering':sum(max(r0[j],0)<=1 for j in boundary),
                'second_only_affordable_entering':sum(max(r1[j],0)<=phi1-Q*18615 for j in boundary)}
    require(all(v>0 for v in controls.values()),'unexpected single-certificate obstruction')
    # Mutations must fail at a mathematical check, not on file opening/format alone.
    tests=[]
    def rejects(label, call):
        try:call()
        except ValueError as e:tests.append({'name':label,'rejected':str(e)});return
        raise RuntimeError('mutation incorrectly accepted: '+label)
    common=(cols,n,phi0,r0,phi1,r1,Q,18615)
    rejects('replace second certificate with D0 (no new obstruction)',lambda:obstruction(cols,n,phi0,r0,phi0,r0,1,18615))
    rejects('remove forced tail from cut',lambda:obstruction(*common,cut=sorted(U-{cols[0][0]})))
    rejects('put START inside cut',lambda:obstruction(*common,cut=sorted(U)+[-1]))
    j=records['frame']['minimum_second_price_column']
    rejects('restore one entering arc as candidate',lambda:obstruction(*common,cut=sorted(U),extra_candidates=(j,)))
    badr=list(r1);badr[j]=phi1-Q*18615
    rejects('lower crossing price to allowed budget',lambda:obstruction(cols,n,phi0,r0,phi1,badr,Q,18615,cut=sorted(U)))
    bad0=list(r0);bad0[0]=-1
    rejects('drop mandatory-column condition',lambda:obstruction(cols,n,phi0,bad0,phi1,r1,Q,18615,cut=sorted(U)))
    rejects('zero certificate scale',lambda:evaluate(cols,n,p1,0))
    badp=copy.deepcopy(p1);badp['PACK'][0]=-1
    rejects('negative unconstrained packing price',lambda:evaluate(cols,n,badp,Q))
    # Check complete saved paths and both exact loss identities. This uses their
    # literal selected columns, not the search solver or any diagnostic code.
    paths=[]
    files=[repo/'data/chain-05/data/path_lns18_loss2.json']
    files += [repo/'data/chain-06/data'/x for x in
              ('path_ils1_loss2.json','path_ban130_loss2.json','path_ban3371_loss3.json','path_ban130_loss3.json')]
    for file in files:
        ids=json.loads(file.read_text())['columns']; require(len(ids)==len(set(ids)),'duplicate path column')
        successors={};coverage=collections.Counter();value=0
        for j in ids:
            require(type(j) is int and 0<=j<len(cols),'path column index')
            a,b,L,_,ts=cols[j];require(a not in successors,'multiple exits')
            successors[a]=(b,j);coverage.update(ts);value+=L
        require(max(coverage.values())<=1,'type reuse')
        visited=set();ordered=[];v=-1
        while v!=-2:
            require(v not in visited and v in successors,'not one terminated path')
            visited.add(v);v,j=successors[v];ordered.append(j)
        require(set(ordered)==set(ids),'extra components')
        losses=[]
        for p,r,phi,q in [(p0,r0,phi0,1),(p1,r1,phi1,Q)]:
            selected=set(ids)
            loss=(sum(p['PACK'][t] for t in range(n) if t not in coverage)+
                  sum(max(-x,0) for j,x in enumerate(r) if j not in selected)+
                  sum(max(r[j],0) for j in selected))
            require(loss==phi-q*value,'loss identity fails')
            losses.append(loss)
        crossings=[j for j in ordered if cols[j][1] in U and cols[j][0] not in U]
        require(crossings,'near-optimal path did not enter U')
        paths.append({'file':file.name,'value':value,'first_loss':losses[0],
                      'second_scaled_loss':losses[1],'crossings':crossings,
                      'crossing_second_prices':[max(r1[j],0) for j in crossings]})
    (out/'column_data.json.gz').write_bytes(gzip.compress(json.dumps({'n':n,'columns':cols}).encode()))
    result={'base_builder':'first implementation, parts 1 and 2, replayed',
            'Q':Q,'phi0':phi0,'phi_star_scaled':phi1,'cuts':records,'single_certificate_controls':controls,
            'negative_controls':tests,'paths':paths,'strict_upper_f':records['frame']['global_integer_value_bound']+1,
            'wall_seconds':time.monotonic()-start}
    (out/'independent-cut-results.json').write_text(json.dumps(result,indent=2))
    print('ALL INDEPENDENT NO-SAT CHECKS PASS',json.dumps(result),flush=True)

if __name__=='__main__':main()
