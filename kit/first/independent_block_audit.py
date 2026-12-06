#!/usr/bin/env python3
"""First implementation, part 2: independent block enumeration, integer dual, zero-loss points.
Reuses only the finite builder of part 1 (independent_check.py) and no other
mathematical code. All checks use exact Python integers. Also exhibits the
limitation of the claimed lift to arbitrary finite-history memory.
Usage: python independent_block_audit.py REPOSITORY OUTPUT_DIR
"""
import sys,json,gzip,hashlib,importlib.util,time
from pathlib import Path
from collections import Counter

def require(ok,msg):
    if not ok:raise ValueError(msg)

repo=Path(sys.argv[1]);outdir=Path(sys.argv[2]);outdir.mkdir(parents=True,exist_ok=True)
root=repo/'data/chain-04';start=time.monotonic()
spec=importlib.util.spec_from_file_location('first_part1',repo/'first/independent_check.py')
b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)
M=b.finite();Z=M['types'];n=len(Z);unpack=b.unpack

def role_transitions(flag,t,queue):
    decoded=[unpack(v) for v in queue]
    if any(q==t and f for q,l,f in decoded):return
    pos=[i for i,(q,l,f) in enumerate(decoded) if q==t]
    if not pos:yield queue,False,0
    if flag and M['cap'][t]==2:return
    for loop in M['CL'][t]:
        if pos and pos[0]!=len(loop)-1:continue
        common=min(len(queue),len(loop))
        if any(queue[i]>>1!=loop[i]>>1 for i in range(common)):continue
        merged=tuple(queue[i]|loop[i] for i in range(common))+(queue[common:] if len(queue)>len(loop) else loop[common:])
        yield merged,True,sum(unpack(v)[1] for v in loop)

catalog={};counts={};hist=[];stats=Counter()
def dfs(t,flag,queue,total,entry):
    old=counts.get(t,(0,0,0,0))
    v,f,o,distance=old
    require((not flag and v==0) or (flag and 0<v<M['cap'][t]),'invalid recursion arrival')
    for newqueue,isopen,d in role_transitions(flag,t,queue):
        if (not isopen and f) or (isopen and (o>=M['cap'][t]-1 or M['cap'][t]>2 and distance+d>len(Z[t]))):continue
        counts[t]=(v+1,f+(not isopen),o+isopen,distance+(d if isopen else 0));hist.append(t)
        if not newqueue:
            key=entry,t,tuple(sorted(counts))
            catalog[key]=max(catalog.get(key,-1),total)
            stats['walks']+=1;stats['max_links']=max(stats['max_links'],len(hist))
        else:
            q,l,nflag=unpack(newqueue[0]);nv=counts.get(q,(0,0,0,0))[0]
            if (nflag and 0<nv<M['cap'][q]) or (not nflag and nv==0):dfs(q,nflag,newqueue[1:],total+l,entry)
        hist.pop()
        if v:counts[t]=old
        else:counts.pop(t)
for t in range(n):dfs(t,0,(),0,t)
expected={}
for line in gzip.open(root/'inputs/blocks_catalog.tsv.gz','rt'):
    if not line.strip() or line.startswith('#'):continue
    e,x,l,L,ts=line.split();key=int(e),int(x),tuple(map(int,ts.split(',')))
    require(key not in expected,'duplicate catalog key');expected[key]=int(l)
require(expected==catalog,'catalog mismatch')
print('INDEPENDENT BLOCK ENUM PASS',len(catalog),dict(stats),flush=True)

# Parse the complete integral potential/packing certificate, without its reader.
D={tag:{} for tag in ('IN','OUT','PACK','MU','NU')}
for line in gzip.open(root/'data/block_cert_18616.tsv.gz','rt'):
    if not line.strip() or line.startswith('#'):continue
    tag,i,value=line.split();i=int(i);value=int(value)
    require(tag in D and i not in D[tag],'unknown/duplicate certificate row');D[tag][i]=value
for tag in ('IN','OUT','PACK'):require(set(D[tag])==set(range(n)),'incomplete certificate group')
for tag in ('MU','NU'):require(set(D[tag])=={0},'incomplete scalar')
require(min(D['PACK'].values())>=0,'negative packing')
keys=sorted(catalog);triples=sorted(M['triples']);nb=len(keys);nf=len(triples)
# Confirm sorted index conventions from the actual primal table metadata / base code separately.
cols=[]
for e,x,ts in keys:
    value=catalog[e,x,ts];a=-D['IN'][e]+D['OUT'][x]+sum(D['PACK'][t] for t in ts)
    cols.append((e,n+x,value,a-value,ts))
for p,q,l in triples:cols.append((n+p,q,l,D['IN'][q]-D['OUT'][p]-l,()))
for t in range(n):cols.append((-1,t,M['g'][t],D['IN'][t]+D['MU'][0]-M['g'][t],()))
for t in range(n):cols.append((n+t,-2,M['tail'][t],-D['OUT'][t]+D['NU'][0]-M['tail'][t],()))
weights={j:-c[3] for j,c in enumerate(cols) if c[3]<0}
phi=D['MU'][0]+D['NU'][0]+sum(D['PACK'].values())+sum(weights.values())
require(phi==18616 and phi>=M['h'],'bound mismatch')
cert_result=dict(phi=phi,threshold=phi+1,columns=len(cols),blocks=nb,free_triples=nf,starts=n,ends=n,positive_upper_terms=len(weights),upper_terms_sum=sum(weights.values()),packing_sum=sum(D['PACK'].values()))
print('INDEPENDENT INTEGER DUAL PASS',json.dumps(cert_result),flush=True)

bestfree={}
for p,q,l in triples:bestfree[p,q]=max(bestfree.get((p,q),-1),l)
point_results=[]
point_files=sorted((root/'data').glob('zpoint*.json.gz'))
require({p.name for p in point_files}=={'zpoint_r0.json.gz','zpoint_satchain1_r2.json.gz','zpoint_satchain1_r3.json.gz'},'missing/unexpected zero-loss point')
for path in point_files:
    raw=json.loads(gzip.decompress(path.read_bytes()));ids=raw['columns']
    require(type(ids) is list and all(type(i) is int and 0<=i<len(cols) for i in ids),'point format')
    require(len(set(ids))==len(ids),'duplicate point id');S=set(ids)
    require(set(weights)<=S,'missing compulsory column')
    balance=Counter();cover=Counter();succ={};chosenblock={};total=0;ns=ne=0
    for j in ids:
        a,c,l,r,ts=cols[j];require(r<=0,'positive slack selected');total+=l
        require(a not in succ,'branching support');succ[a]=c
        if j<nb:chosenblock[a]=j
        if a>=0:balance[a]-=1
        if c>=0:balance[c]+=1
        ns+=a==-1;ne+=c==-2
        cover.update(ts)
    require(ns==ne==1 and not any(balance.values()),'balance/endpoints')
    require(all(cover[t]<=1 and (D['PACK'][t]==0 or cover[t]==1) for t in range(n)),'packing')
    require(total==phi,'point not tight')
    seen=set();pathblocks=[];v=-1
    while v!=-2:
        require(v not in seen and v in succ,'path cycle/termination');seen.add(v)
        if v in chosenblock:pathblocks.append(chosenblock[v])
        v=succ[v]
    remaining=set(succ)-seen;cycles=[]
    while remaining:
        v0=min(remaining);v=v0;cy=[];local=set()
        while v not in local:
            require(v in remaining,'cycle joins another component');local.add(v)
            if v in chosenblock:cy.append(chosenblock[v])
            v=succ[v]
        require(v==v0,'cycle has tail');remaining-=local;require(len(cy)>=2,'two-step block/free loop');cycles.append(cy)
    sizes=sorted(map(len,cycles));numblocks=sum(j<nb for j in ids)
    lifted_total=0;pair_balance=Counter();pair_cover=Counter();pair_edges=0
    for seq,cyclic in [(pathblocks,False)]+[(c,True) for c in cycles]:
        require(seq,'empty component')
        if not cyclic:
            first,last=keys[seq[0]],keys[seq[-1]]
            lifted_total+=M['g'][first[0]]+catalog[first]+M['tail'][last[1]]
            pair_balance[seq[0]]+=1;pair_balance[seq[-1]]-=1;pair_cover.update(first[2])
        for i in range(len(seq) if cyclic else len(seq)-1):
            B,C=seq[i],seq[(i+1)%len(seq)];kb,kc=keys[B],keys[C]
            require(not(set(kb[2])&set(kc[2])),'adjacent blocks conflict')
            require((kb[1],kc[0]) in bestfree,'no free connection')
            lifted_total+=bestfree[kb[1],kc[0]]+catalog[kc]
            pair_balance[B]-=1;pair_balance[C]+=1;pair_cover.update(kc[2]);pair_edges+=1
    require(not any(pair_balance.values()) and pair_cover==cover and lifted_total==phi,'pair lift mismatch')
    # Exact counterexample to "every cycle lifts to any k-history": the unique
    # cyclic history of a cycle of m blocks has a repeated block when k>=m.
    bad=None
    if cycles:
        cy=min(cycles,key=len);k=len(cy);next_block=cy[0]
        remembered=set().union(*(set(keys[j][2]) for j in cy))
        overlap=sorted(remembered.intersection(keys[next_block][2]));require(overlap,'missing memory conflict')
        bad=dict(memory_k=k,cycle_blocks=cy,closing_block=next_block,repeated_types=overlap)
    row=dict(file=path.name,value=total,path_blocks=len(pathblocks),cycles=len(cycles),cycle_blocks=sum(sizes),selected_blocks=numblocks,pair_lift_value=lifted_total,pair_edges=pair_edges,cycle_size_histogram=dict(Counter(sizes)),shortest_cycle=sizes[0] if sizes else None,memory_counterexample=bad)
    point_results.append(row);print('INDEPENDENT ZERO-LOSS PASS',json.dumps(row),flush=True)
    # Export decompositions for future reproducibility.
    (outdir/(path.name.replace('.json.gz','')+'-decomposition.json')).write_text(json.dumps(dict(path_blocks=pathblocks,cycles=cycles),indent=2))

# Independently reconstruct the best word's canonical chain and block loss identity.
word=(root/'witnesses/w18591.txt').read_text().splitlines()[0]
require(set(word)<={'0','1'} and len(word)==18591,'best word format')
occ=[]
for t,z in enumerate(Z):
    first=word.find(z);at=first
    while at>=0:
        require(at-first<=len(z),'best word violates W0')
        occ.append((at+len(z)-1,at,t));at=word.find(z,at+1)
occ.sort();require(len({e for e,s,t in occ})==len(occ),'ambiguous minimal end')
links=[];q=0
for e,s,t in occ:
    require(s>=q,'nested minimal occurrence');links.append((t,s-q+1));q=s+1
last={t:i for i,(t,l) in enumerate(links)};wordblocks=[];a=0;frontier=-1
for i,(t,l) in enumerate(links):
    frontier=max(frontier,last[t])
    if i==frontier:
        key=(links[a][0],t,tuple(sorted({v for v,lm in links[a:i+1]})))
        require(key in catalog,'word block not in complete catalog')
        wordblocks.append((key,links[a][1],sum(lm for v,lm in links[a+1:i+1])));a=i+1
require(a==len(links),'unfinished block partition')
kid={k:i for i,k in enumerate(keys)};tid={t:i+nb for i,t in enumerate(triples)}
selected=[nb+nf+wordblocks[0][0][0]]
for i,(key,incoming,actual) in enumerate(wordblocks):
    selected.append(kid[key]);require(actual<=catalog[key],'weight dominance')
    if i:selected.append(tid[wordblocks[i-1][0][1],key[0],incoming])
selected.append(nb+nf+n+wordblocks[-1][0][1]);require(len(set(selected))==len(selected),'repeated word column')
used=Counter(t for key,lm,act in wordblocks for t in key[2]);require(max(used.values())==1,'type spans blocks')
path_value=sum(cols[j][2] for j in selected)
ltype=sum(D['PACK'][t] for t in range(n) if t not in used)
lw=sum(v for j,v in weights.items() if j not in set(selected))
lcol=sum(max(cols[j][3],0) for j in selected)
require(phi-path_value==ltype+lw+lcol and path_value>=len(word),'loss identity')
word_result=dict(length=len(word),sha256=hashlib.sha256(word.encode()).hexdigest(),chain_links=len(links),blocks=len(wordblocks),path_value=path_value,loss_unused_types=ltype,loss_unused_column_bounds=lw,loss_column_slack=lcol,loss_realization=path_value-len(word),total_loss=phi-len(word))
print('INDEPENDENT WORD BLOCK IDENTITY PASS',json.dumps(word_result),flush=True)
result=dict(word=word_result,certificate=cert_result,block_enumeration=dict(stats,distinct=len(catalog)),points=point_results,wall_s=time.monotonic()-start)
(outdir/'independent-block-results.json').write_text(json.dumps(result,indent=2))
print('ALL INDEPENDENT CHECKS PASS',result['wall_s'],flush=True)
