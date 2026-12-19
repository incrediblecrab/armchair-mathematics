```python
import itertools as I, time
from functools import lru_cache
from collections import Counter, defaultdict
from operator import itemgetter
import numpy as np
import networkx as nx
from pysat.solvers import Glucose4

t0=time.monotonic()
K=range(4)
S=list(I.permutations(K,2))
idx={p:i for i,p in enumerate(S)}
def norm(t):
    m={c:i for i,c in enumerate(dict.fromkeys(t))}
    return tuple(m[c] for c in t)
U=sorted({norm(s+t) for s,t in I.product(S,repeat=2)})
atoms=(1,12,114)
assert all(any(h&m==h for h in atoms) for m in (1,12,51,99,114))
def net(h,x,l,r,e):
    return x!=l and r!=e and bool(h>>U.index(norm((x,l,r,e)))&1)
def missing(a,b,c):
    assert a!=b and a!=c
    return b if b==c else 6-a-b-c
def pack(a): return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def unpack(m,n):
    return np.unpackbits(np.frombuffer(m.to_bytes((n+7)//8,"little"),dtype=np.uint8),
                         count=n,bitorder="little").astype(bool)

# A rung now permits an independent two-pole on EACH of its three edges,
# not just on the final spokes. A lower-bound boundary mask suffices.
# Project each old-terminal list (x,f) through a leg network onto (a,r),
# the new vertex colour and the colour it receives from that leg.
legs={h:np.array([[any(net(h,x,l,r,a) for l in K if l not in (x,f)) for a,r in S]
                  for x,f in S],dtype=bool) for h in atoms}
cross={}
for h in atoms:
    T=np.zeros((144,144),dtype=bool)
    for i,((a,r),(b,s)) in enumerate(I.product(S,repeat=2)):
        for z,w in I.product(K,repeat=2):
            if net(h,a,z,w,b):
                u=idx[a,missing(a,r,z)]; v=idx[b,missing(b,s,w)]
                T[i,12*u+v]=True
    cross[h]=T
allrules=[]
for g,h,k in I.product(atoms,repeat=3):
    allrules.append(np.kron(legs[g],legs[h])@cross[k])
plain=allrules[0]
for i,((x,f),(y,g)) in enumerate(I.product(S,repeat=2)):
    exact={12*idx[a,missing(a,x,b)]+idx[b,missing(b,y,a)]
           for a,b in I.permutations(K,2) if a not in (x,f) and b not in (y,g)}
    assert set(np.flatnonzero(plain[i]))==exact

def compile_rules(rules):
    fail=defaultdict(int)
    hist=Counter()
    for i in range(144):
        ms=sorted({pack(m[i]) for m in rules},key=lambda m:(m.bit_count(),m))
        minimal=[]
        for m in ms:
            assert m
            if not any(z&m==z for z in minimal): minimal.append(m)
        hist[len(minimal)]+=1
        for m in minimal: fail[m]|=1<<i
    bysize=defaultdict(list)
    for m,bad in fail.items(): bysize[m.bit_count()].append((m,bad))
    bysize=sorted(bysize.items())
    print('rung choices',len(rules),'minimal successor counts by input',sorted(hist.items()),
          'distinct successor obligations',len(fail),flush=True)
    full=(1<<144)-1
    @lru_cache(maxsize=100000)
    def rowpre(buf):
        target=int.from_bytes(buf,'little')
        if target==full: return b'\xff'*18
        miss=144-target.bit_count(); bad=0
        for size,vals in bysize:
            if size>miss: break
            for m,who in vals:
                if not target&m: bad|=who
        return (full^bad).to_bytes(18,'little')
    return rowpre
robust=compile_rules(allrules)
bare=compile_rules([plain])

pairs=list(I.combinations(range(5),2))
O=[(0,)+s for s in I.permutations(range(1,5)) if s[0]<s[-1]]
pw=np.array([12**j for j in range(5)],dtype=np.int32)
raw=np.arange(12**5,dtype=np.int32)
D0=(raw[:,None]//pw%12).astype(np.int8)
canon=raw.copy()
for f in I.permutations(K):
    r=np.array([idx[f[a],f[b]] for a,b in S],dtype=np.int32)
    canon=np.minimum(canon,r[D0]@pw)
rep,lookup=np.unique(canon,return_inverse=True)
N=len(rep); D=D0[rep]
assert N==10376
outs=sorted({tuple(idx[z[i:i+2]] for i in (0,2,4))
             for z in (norm(a+b+c) for a,b,c in I.product(S,repeat=3))})
proj=[]; take=[]
for i,j in pairs:
    other=[q for q in range(5) if q not in (i,j)]
    rem=np.array(outs,dtype=np.int32)@pw[other]
    loc=np.array([pw[i]*a+pw[j]*b for a,b in I.product(range(12),repeat=2)],dtype=np.int32)
    H=lookup[rem[:,None]+loc[None,:]]
    u,first=np.unique(H,return_index=True)
    assert np.array_equal(u,np.arange(N))
    proj.append(H); take.append(first)
def pre(target,a,rule):
    rows=np.packbits(target[proj[a]],axis=1,bitorder='little')
    out=b''.join(rule(r.tobytes()) for r in rows)
    d=np.unpackbits(np.frombuffer(out,dtype=np.uint8),bitorder='little')
    return d[take[a]].astype(bool)

P=[p for p in I.product(K,repeat=5) if all(p[i]!=p[i-1] for i in range(5))]
compat={h:np.array([[any(net(h,x,l,r,e) for l in K if l not in (x,f)
                          for r in K if r not in (e,g)) for e,g in S] for x,f in S])
        for h in atoms}
B={(i,h,t):pack(compat[h][D[:,i],t]) for i in range(5) for h in atoms for t in range(12)}
def target(hs):
    m=0
    for p in P:
        x=(1<<N)-1
        for i,h in enumerate(hs):
            x&=B[i,h,idx[p[i],missing(p[i],p[i-1],p[(i+1)%5])]]
        m|=x
    return m
common=(1<<N)-1
for hs in I.product(atoms,repeat=5): common&=target(hs)
assert common.bit_count()==3915 and target((1,)*5).bit_count()==5880
top=unpack(common,N)
boot=np.zeros((12,N),dtype=bool)
for p in P:
    fs=[missing(p[i],p[i-1],p[(i+1)%5]) for i in range(5)]
    for h,o in enumerate(O):
        boot[h,lookup[sum(12**j*idx[p[i],fs[i]] for i,j in enumerate(o))]]=True
F=[tuple((v+s*j)%5 for j in range(5)) for v in range(5) for s in (1,-1)]
per=[lookup[D[:,np.argsort(f)].astype(np.int32)@pw] for f in F]
act=[[pairs.index(tuple(sorted((f[i],f[j])))) for i,j in pairs] for f in F]
reps={}
done=set()
for a,b in I.product(range(10),repeat=2):
    if (a,b) in done: continue
    orbit={}
    for i in range(10): orbit[act[i][a],act[i][b]]=np.argsort(per[i])
    done.update(orbit); reps[a,b]=orbit
assert len(reps)==12
def induction(rule):
    B1=np.array([pre(top,j,rule) for j in range(10)])
    W=np.array([[pre(b,j,rule) for b in B1] for j in range(10)])
    base=W.copy()
    for it in range(1,101):
        new=W.copy()
        for (a,b),ob in reps.items():
            w=W[a,b].copy()
            for c in range(10): w&=pre(W[b,c],a,rule)
            for (p,q),f in ob.items(): new[p,q]=w[f]
        assert not (new&~W).any()
        if np.array_equal(new,W): break
        W=new
        if not W.any(): break
    else: raise RuntimeError('did not converge')
    assert not (W&~base).any()
    for a,b,c in I.product(range(10),repeat=3):
        assert not (W[a,b]&~pre(W[b,c],a,rule)).any()
    tabs=[top[None,:],B1,W.reshape(100,N)]
    mg=[min(int(np.count_nonzero(boot&r,axis=1).min()) for r in t) for t in tabs]
    print('induction',('27 decorated rungs' if rule is robust else 'bare rungs'),
          'passes',it,'minimum winning states',int(W.sum(axis=2).min()),
          'minimum pentagonal seed intersections (0,1,>=2)',mg,
          'seconds',round(time.monotonic()-t0,1),flush=True)
    return tabs,mg
tabs,mg=induction(robust)
decorated=min(mg)>0
if not decorated:
    print('failed common strategy is NOT a graph obstruction; testing final decorations only',flush=True)
    tabs,mg=induction(bare)
    assert min(mg)>0

# Check all small seed caps against each obligation. A missed common
# obligation need not mean any particular decorated graph is four-empty.
families=[]
for tab in tabs:
    goals=[]
    for o in O:
        reorder=lookup[D[:,o].astype(np.int32)@pw]
        goals.extend(a[reorder] for a in tab)
    pk=np.unique(np.packbits(np.array(goals),axis=1,bitorder='little'),axis=0)
    arr=np.unpackbits(pk,axis=1,count=N,bitorder='little').astype(bool)
    acc=[int.from_bytes(b.tobytes(),'little') for b in np.packbits(arr.T,axis=1,bitorder='little')]
    families.append((len(arr),acc))
print('distinct common obligations', [n for n,_ in families],flush=True)

def kernels():
    level=[((0,0),(0,1),(1,1)),((0,1),)*3]
    yield 2,level
    for m in (4,6,8,10):
        a,b=m-2,m-1; buckets=defaultdict(list); out=[]
        def add(E):
            E=tuple(sorted((min(x,y),max(x,y)) for x,y in E))
            g=nx.MultiGraph(); g.add_edges_from(E)
            local={v:(g.number_of_edges(v,v),tuple(sorted(len(d) for d in g[v].values()))) for v in g}
            key=tuple(sorted(tuple(sorted((d,local[v]) for v,d in D.items()))
                             for _,D in nx.all_pairs_shortest_path_length(g)))
            if any(nx.is_isomorphic(g,h) for h in buckets[key]): return
            buckets[key].append(g); out.append(E)
        for E in level:
            for i,(u,v) in enumerate(E):
                R=E[:i]+E[i+1:]
                add(R+((u,a),(a,b),(a,b),(b,v)))
                add(R+((u,a),(v,a),(a,b),(b,b)))
                for j in range(i+1,len(E)):
                    x,y=E[j]
                    add(E[:i]+E[i+1:j]+E[j+1:]+((u,a),(v,a),(x,b),(y,b),(a,b)))
        level=sorted(out); yield m,level
def placements(E):
    st={}; lo=[]; ties=[]
    for i,(u,v) in enumerate(E):
        st.setdefault((u,v),i)
        other=i>st[u,v]
        if other: ties.append((i-1,i))
        lo.append(2 if u==v else int(other))
    r=5-sum(lo)
    if r<0: return
    g=nx.MultiGraph(); g.add_edges_from(E)
    perms={tuple(st[tuple(sorted((f[u],f[v])))]+i-st[u,v] for i,(u,v) in enumerate(E))
           for f in nx.algorithms.isomorphism.MultiGraphMatcher(g,g).isomorphisms_iter()}
    perms.discard(tuple(range(len(E))))
    maps=[itemgetter(*p) for p in perms]
    for extra in I.combinations_with_replacement(range(len(E)),r):
        L=lo.copy()
        for i in extra: L[i]+=1
        if any(L[i]>L[j] for i,j in ties): continue
        L=tuple(L)
        if all(L<=f(L) for f in maps): yield L
def make(m,E,L):
    A=[[] for _ in range(m+5)]; t=m
    for (u,v),d in zip(E,L):
        z=(u,*range(t,t+d),v); t+=d
        for a,b in zip(z,z[1:]): A[a].append(b); A[b].append(a)
    assert t==len(A) and all(v not in row and len(set(row))==len(row)==(3 if v<m else 2)
                             for v,row in enumerate(A))
    return A
def classify(A):
    n=len(A); ports=list(range(n-5,n)); near=sorted({v for u in ports for v in [u,*A[u]]})
    F=[]
    for v,row in enumerate(A):
        X=list(range(4*v+1,4*v+5)); F.append(X)
        F.extend((-a,-b) for a,b in I.combinations(X,2))
        for w in row:
            if w>v: F.extend((-a,-a-4*(w-v)) for a in X)
        if len(row)==3:
            u,w,z=[1+4*q for q in row]
            F.extend((-u-c,-w-c,-z-c) for c in K)
            F.extend((-u-a,-w-b,-z-c) for a,b,c in I.permutations(K,3))
    F.append((1,)); F.append((2+4*A[0][0],))
    need=[(1<<l)-1 for l,_ in families]; models=0
    with Glucose4(bootstrap_with=F) as s:
        while any(need) and s.solve():
            m=s.get_model()
            c=[next(d for d in K if m[4*v+d]>0) for v in range(n)]
            assert all(c[v] not in {c[w] for w in row} and (len(row)==2 or len({c[w] for w in row})==2)
                       for v,row in enumerate(A))
            q=int(lookup[sum(12**j*idx[c[v],missing(c[v],c[A[v][0]],c[A[v][1]])] for j,v in enumerate(ports))])
            for i,(_,acc) in enumerate(families): need[i]&=~acc[q]
            models+=1
            if any(need): s.add_clause([-(1+4*v+c[v]) for v in near])
    return tuple(h.bit_count() for h in need) if models else 'open four empty'

for m,es in kernels():
    stats=Counter(); examples={}; full=True
    for j,E in enumerate(es):
        if time.monotonic()-t0>250:
            full=False; break
        for L in placements(E):
            q=classify(make(m,E,L)); stats[q]+=1
            if q!=(0,0,0) and q not in examples: examples[q]=(j,L)
    print('seed order',m+5,'complete?',full,'count',sum(stats.values()),'histogram of missed common obligations',
          sorted(stats.items(),key=str),'first exceptional parameters',list(examples.items())[:5],
          'seconds',round(time.monotonic()-t0,1),flush=True)
    if not full: break
print('all rung edges decorated?',decorated,flush=True)
```
