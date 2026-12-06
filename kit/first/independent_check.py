#!/usr/bin/env python3
"""First implementation, part 1: independent finite reconstruction and certificate closure proof.
No imports from other programs. Source: the definitions of the scan (sliding chain).
The certificate's state set must contain every start and be closed under EVERY
outgoing rule. Exact reachability is deliberately not trusted or required.
Cut contributions use bit-set differences, not the author's arc-index method.
"""
from pathlib import Path
from collections import deque,Counter
from functools import lru_cache
import gzip,sys,json,time,hashlib

def need(ok,msg):
    if not ok: raise ValueError(msg)
@lru_cache(None)
def rank2(w):
    return any(w[:a]==w[-a:] for a in range(1,(len(w)-1)//2+1))
def rank3(w):
    return any(w[:a]==w[-a:] and rank2(w[:a]) for a in range(3,(len(w)-1)//2+1))
def shortest(w):
    for n in range(7,len(w)+1):
        if rank3(w[-n:]): return w[-n:]
    return None

def finite():
    free=['']; todo=['']; leaves=[]
    while todo:
        w=todo.pop()
        for c in '01':
            v=w+c; z=shortest(v)
            if z is None:
                need(len(v)<65,'tree depth guard'); free.append(v);todo.append(v)
            else: leaves.append((v,z))
    types=sorted({z for _,z in leaves}); ids={z:i for i,z in enumerate(types)};n=len(types)
    g=[0]*n; cap=[];periods=[];bytail={}
    for i,z in enumerate(types):
        g[i]=max(len(b)-len(z)+1 for b,t in leaves if t==z)
        bytail.setdefault(z[1:],[]).append(i)
        ds={d for d in range(1,len(z)) if z[d:]==z[:-d]}|{len(z)};periods.append(ds)
        adj=[sum(1<<b for b in range(len(z)+1) if abs(a-b) in ds) for a in range(len(z)+1)]
        def clique(bits):
            best=0
            while bits:
                if bits.bit_count()<=best: break
                low=bits&-bits;v=low.bit_length()-1;bits^=low
                best=max(best,1+clique(bits&adj[v]))
            return best
        cap.append(1+clique(adj[0]))
    longest={w:len(w) for w in free}
    for w in sorted(free,key=len,reverse=True):
        if w: longest[w[:-1]]=max(longest[w[:-1]],longest[w])
    tail=[longest[z[1:]] for z in types]
    triples=set()
    for b,z in leaves:
        q=ids[z];ell=len(b)-len(z)+1
        for stop in range(1,len(b)):
            for p in bytail.get(b[:stop],[]):triples.add((p,q,ell))
    # Aho-Corasick matching of the independently reconstructed minimal types.
    go=[{}];failure=[0];out=[[]]
    for i,z in enumerate(types):
        v=0
        for c in z:
            if c not in go[v]:go[v][c]=len(go);go.append({});failure.append(0);out.append([])
            v=go[v][c]
        out[v].append(i)
    que=deque()
    for c in '01':
        if c in go[0]:que.append(go[0][c])
        else:go[0][c]=0
    while que:
        v=que.popleft()
        for c in '01':
            if c in go[v]:
                w=go[v][c]; failure[w]=go[failure[v]][c];out[w]+=out[failure[w]];que.append(w)
            else:go[v][c]=go[failure[v]][c]
    def hits(w):
        v=0;ans=[]
        for e,c in enumerate(w):
            v=go[v][c]
            for i in out[v]:ans.append((e,e-len(types[i])+1,i))
        return ans
    # All minimal instances ending in a boundary leaf recover exactly z(B).
    for b,z in leaves:
        hs=hits(b);need(len(hs)==1 and types[hs[0][2]]==z and hs[0][0]==len(b)-1,'minimal dictionary/leaf')
    loops={};CL=[[] for _ in types];O=[set() for _ in types];C=[set() for _ in types]
    for i,z in enumerate(types):
        for d in sorted(periods[i]):
            y=z[:d]+z;hs=hits(y);first={};bad=False
            for e,s,j in hs:
                first.setdefault(j,s)
                if s-first[j]>len(types[j]):bad=True;break
            if bad:continue
            qstart=1;p=i;steps=[]
            while qstart<=d:
                match=next(((e,s,j) for e,s,j in hs if s>=qstart),None)
                need(match is not None,'loop has no next hit')
                e,s,j=match;ell=s-qstart+1;t=(p,j,ell)
                need(t in triples,'loop triple missing');steps.append(t)
                if s==d:
                    need(j==i and e==len(y)-1,'loop closing mismatch');break
                if s>d:break
                p=j;qstart=s+1
            if s!=d:continue
            need(sum(t[2] for t in steps)==d,'loop distance')
            loops[i,d]=tuple(steps);O[i].add(steps[0]);C[i].add(steps[-1])
            if all(t[1]!=i for t in steps[:-1]):
                CL[i].append(tuple(pack(t[1],t[2],k==len(steps)-1) for k,t in enumerate(steps)))
    outgoing=[[] for _ in types]
    for p,q,ell in sorted(triples):outgoing[p].append((q,ell))
    ans={'types':types,'cap':cap,'g':g,'tail':tail,'triples':triples,'loops':loops,'CL':CL,'O':O,'C':C,'outgoing':outgoing,'h':max(map(len,free))}
    print('INDEPENDENT finite',json.dumps({'nodes':len(free),'leaves':len(leaves),'types':n,'triples':len(triples),'loops':len(loops),'h':ans['h'],'cap_distribution':dict(Counter(cap))}),flush=True)
    return ans

def pack(q,ell,flag):
    need(0<ell<32,'advance encoding overflow');return ((q*32+ell)<<1)|bool(flag)
def unpack(t):return t>>6,(t>>1)&31,t&1

def read_m3(path):
    headers={};multipliers={};keys=[];index={};phi=[];cuts=[]
    with gzip.open(path,'rt',encoding='ascii') as f:
        for line in f:
            if not line.strip() or line.startswith('#'):continue
            a=line.split();tag=a.pop(0)
            if tag=='T':
                i=int(a[0]);need(i not in multipliers and len(a)==6,'T format');multipliers[i]=tuple(map(int,a[1:]))
            elif tag=='N':
                kind,z,pend,val=a;phase={'A':0,'B':1,'P':2}[kind];seq=[]
                if pend!='-':
                    for token in pend.split(','):
                        flag=token.endswith('*');q,l=token.rstrip('*').split('/');seq.append(pack(int(q),int(l),flag))
                key=(phase,int(z),tuple(seq));need(key not in index,'duplicate state')
                index[key]=len(keys);keys.append(key);phi.append(int(val))
            elif tag=='C':
                w,role,zeta= a[:3];s=list(map(int,a[3:]));need(len(s)==len(set(s)),'cut duplicate')
                cuts.append((int(w),role,int(zeta),s))
            else:
                need(tag not in headers,'duplicate header');headers[tag]=a
    need(headers['MODEL']==['M3'],'M3 required')
    return headers,multipliers,keys,index,phi,cuts

def verify_m3(path,M):
    H,mult,keys,index,phi,cuts=read_m3(path);n=len(M['types']);nn=len(keys)
    need(set(mult)==set(range(n)),'type coverage');need(all(len(v)==5 and min(v)>=0 for v in mult.values()),'multiplier sign')
    scale=int(H['SCALE'][0]);mu=int(H['MU'][0]);nu=int(H['NU'][0]);need(scale>0,'scale')
    membership=[0]*nn;weights=[];bonus_f={};bonus_o={}
    for c,(w,role,zeta,subset) in enumerate(cuts):
        need(0<=w<n and zeta>=0 and role in ('final','open','first'),'invalid cut')
        weights.append(zeta*(M['cap'][w]-1 if role=='open' else 1))
        for v in subset:
            need(0<=v<nn,'cut node outside set');membership[v]|=1<<c
            phase,z,_=keys[v]
            if phase!=2 and z==w:
                if role=='final' or (role=='first' and phase==0):bonus_f[v]=bonus_f.get(v,0)+zeta
                if role=='open' or (role=='first' and phase==0):bonus_o[v]=bonus_o.get(v,0)+zeta
    @lru_cache(None)
    def weight(mask):
        total=0
        while mask:
            low=mask&-mask;total+=weights[low.bit_length()-1];mask^=low
        return total
    count=tight=0;kinds=Counter()
    def arc(src,target,ell,kind,charge):
        nonlocal count,tight
        need(target in index,'state set not closed');dst=index[target]
        kappa=-weight(membership[dst]&~membership[src])
        if kind=='final':kappa+=bonus_f.get(src,0)
        elif kind=='open':kappa+=bonus_o.get(src,0)
        slack=phi[src]-phi[dst]+charge+kappa-scale*ell
        need(slack>=0,f'negative edge inequality {src} {kind}');count+=1;tight+=slack==0;kinds[kind]+=1
    for src,(phase,z,seq) in enumerate(keys):
        need(0<=z<n,'state type invalid')
        if phase==2:
            if seq:
                q,ell,f=unpack(seq[0]);arc(src,(f,q,seq[1:]),ell,'forced',0)
            else:
                for q,ell in M['outgoing'][z]:arc(src,(0,q,()),ell,'free',mult[q][3])
            continue
        decoded=[unpack(t) for t in seq]
        if any(q==z and f for q,l,f in decoded):continue
        positions=[i for i,(q,l,f) in enumerate(decoded) if q==z]
        V,F,O,FF,FIRST=mult[z];charge=V+(FIRST if phase==0 else 0)
        if not positions:arc(src,(2,z,seq),0,'final',charge+F)
        if phase==1 and M['cap'][z]==2:continue
        for L in M['CL'][z]:
            if positions and positions[0]!=len(L)-1:continue
            shared=min(len(seq),len(L))
            if any((seq[k]>>1)!=(L[k]>>1) for k in range(shared)):continue
            merged=tuple(seq[k]|L[k] for k in range(shared))+(seq[shared:] if len(seq)>len(L) else L[shared:])
            arc(src,(2,z,merged),0,'open',charge+O)
    for z in range(n):
        first=index.get((0,z,()));last=index.get((2,z,()))
        need(first is not None and last is not None,'endpoint absent')
        need(mu-phi[first]+mult[z][3]-weight(membership[first])>=scale*M['g'][z],'start inequality')
        need(phi[last]+nu>=scale*M['tail'][z],'end inequality')
    total=mu+nu+sum(M['cap'][z]*v[0]+v[1]+(M['cap'][z]-1)*v[2]+v[3]+v[4] for z,v in mult.items())
    bound=max(M['h'],total//scale);need(bound==int(H['CLAIM_FREE_LENGTH_BOUND'][0]),'claim mismatch')
    result={'file':path.name,'file_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'state_set_size':nn,'arcs_checked':count,'tight':tight,'kinds':dict(kinds),'cuts':len(cuts),'numerator':total,'denominator':scale,'free_length_bound':bound,'threshold_bound':bound+1,'method':'all-source inclusion + full outgoing closure of supplied state set; independently reconstructed finite objects'}
    print('INDEPENDENT CERTIFICATE PASS',json.dumps(result),flush=True);return result

def old_optimum(root,M):
    Z=M['types'];zi={z:i for i,z in enumerate(Z)};G={}
    for p,q,l in M['triples']:G[p,q]=max(G.get((p,q),0),l)
    dual={}
    for ln in (root/'certificates/inputs/f42_dual.txt').read_text().splitlines():
        if not ln.strip() or ln.startswith('#'):continue
        z,k,g,a,b=ln.split();dual[zi[z]]=tuple(map(int,(k,g,a,b)))
    need(set(dual)==set(range(len(Z))),'old dual coverage')
    for i,(k,g,a,b) in dual.items():need(k>=M['cap'][i] and min(a,b)>=0,'old dual signs/cap')
    for (p,q),l in G.items():need(dual[p][2]+dual[q][3]>=l,'old dual inequality')
    y={};out=Counter();inc=Counter()
    for ln in (root/'certificates/old_lp_primal.txt').read_text().splitlines():
        if not ln.strip() or ln.startswith('#'):continue
        p,q,k=ln.split();p,q=zi[p],zi[q];k=int(k)
        need((p,q) in G and (p,q) not in y and k>=0,'old primal row');y[p,q]=k;out[p]+=k;inc[q]+=k
    for z in range(len(Z)):need(out[z]<=M['cap'][z] and inc[z]<=M['cap'][z],'old primal capacity')
    p=sum(k*G[e] for e,k in y.items());d=sum(k*(a+b) for k,g,a,b in dual.values());need(p==d,'primal dual values differ')
    print('INDEPENDENT OLD OPTIMUM',p,flush=True);return p

if __name__=='__main__':
    start=time.monotonic();root=Path(sys.argv[1]);M=finite();results=[]
    for name in ['m3_cuts.cert.gz','m3.cert.gz']:results.append(verify_m3(root/'certificates'/name,M))
    old=old_optimum(root,M)
    print(json.dumps({'results':results,'old_lp_optimum':old,'wall_seconds':time.monotonic()-start}),flush=True)
