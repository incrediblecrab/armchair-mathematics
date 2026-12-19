```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from math import comb, gcd, lcm
import random, time
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, block_diag, hstack, vstack

# Can one corner law work for EVERY tile and orientation even below 7/3?
# Units: each vertex needs coverage 1; total corner mass is minimized.
def subdiv(n, paths):
    g=nx.empty_graph(n)
    for u,v,d in paths:
        j=len(g)
        nx.add_path(g,[u,*range(j,j+d-1),v])
    return g
P=subdiv(6,[(0,1,3),(0,2,3),(0,3,3),(1,2,3),(1,4,2),
           (2,5,2),(3,4,1),(3,5,1),(4,5,2)])
N=subdiv(4,[(0,1,7),(2,3,7),(0,2,1),(0,3,1),(1,2,1),(1,3,1)])
G={'P':P,'N':N}
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def trace(m,f):
    return sum(((m>>v)&1)<<i for i,v in enumerate(f))
corners=list(combinations(range(4),3))
tiles={}; orders={}; IS={}; adj={}
for h,g in G.items():
    ok,em=nx.check_planarity(g); assert ok
    seen=set()
    fs=[em.traverse_face(u,v,seen) for u in em for v in em[u] if (u,v) not in seen]
    fs=sorted(min(tuple(f[(a+s*i)%9] for i in range(9)) for a in range(9) for s in (-1,1))
              for f in fs if len(f)==9)
    A=[tuple(m[v] for v in g) for m in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    adj[h]=[(1<<v)|sum(1<<u for u in g[v]) for v in g]
    ms=[0]
    for v in g:
        ms += [m|(1<<v) for m in ms if not m&adj[h][v]]
    IS[h]=ms
    pairs=set()
    for f in fs:
        for i in range(3):
            p=f[i::3]
            pairs.add(min(tuple(sorted(a[v] for v in p)) for a in A))
    tiles[h]=sorted(pairs)
    orders[h]=sorted({min(tuple(a[v] for v in p) for a in A)
                      for triple in pairs for p in permutations(triple)})
print("unordered port orbit representatives",tiles,"ordered counts",{h:len(v) for h,v in orders.items()},flush=True)

@lru_cache(None)
def disk(h,p):
    g=G[h]
    inside=sorted(set(g)-set(p))
    full=sum(1<<i for i in inside)
    ms=[]; ts=[]
    for m in IS[h]:
        cov=0
        for v in bits(m): cov |= adj[h][v]
        if cov&full==full:
            ms.append(trace(m,inside)); ts.append(trace(m,p))
    rr=[];cc=[]
    for j,m in enumerate(ms):
        for i in bits(m): rr.append(i);cc.append(j)
    V=coo_matrix((np.ones(len(rr),dtype=int),(rr,cc)),shape=(len(inside),len(ms))).tocsr()
    T=coo_matrix((np.ones(len(ts),dtype=int),(ts,range(len(ts)))),shape=(8,len(ms))).tocsr()
    return V,T,ms,ts,inside

def exactprod(A,x):
    A=A.tocsc(); y=[F(0)]*A.shape[0]
    for j in np.flatnonzero([bool(v) for v in x]):
        for i,k in zip(A.indices[A.indptr[j]:A.indptr[j+1]],A.data[A.indptr[j]:A.indptr[j+1]]):
            y[i]+=int(k)*x[j]
    return y
def rational(x,d):
    return [F(float(v)).limit_denominator(d) if abs(v)>1e-10 else F(0) for v in x]

def solve(tags,universal=False):
    ds=[disk(*tag) for tag in tags]
    groups=([[m for m in range(16) if m.bit_count()==i] for i in range(5)]
            if universal else [[m] for m in range(16)])
    nq=len(groups)
    root=np.array([[sum(m>>i&1 for m in group) for group in groups] for i in range(4)],dtype=int)
    faces=[corners[0]]*len(ds) if universal else corners
    key=np.array([[sum(trace(m,f)==t for m in group) for group in groups]
                  for f in faces for t in range(8)],dtype=int)
    V=block_diag([root]+[d[0] for d in ds],format='csr')
    C=hstack([key,-block_diag([d[1] for d in ds])],format='csr')
    c=np.zeros(V.shape[1],dtype=int); c[:nq]=list(map(len,groups))
    z=linprog(c,A_eq=C,b_eq=np.zeros(C.shape[0]),A_ub=-V,b_ub=-np.ones(V.shape[0]),
              bounds=(0,None),method='highs-ds')
    assert z.success,z.message
    for limit in (5000,1000000,1000000000):
        x=rational(z.x,limit)
        w=rational(-z.ineqlin.marginals,limit)
        y=rational(z.eqlin.marginals,limit)
        value=sum(len(group)*x[j] for j,group in enumerate(groups))
        if min(x)<0 or min(exactprod(V,x))<1 or any(exactprod(C,x)): continue
        if min(w)<0 or sum(w)!=value: continue
        a,b=exactprod(V.T,w),exactprod(C.T,y)
        if all(u+v<=int(t) for u,v,t in zip(a,b,c)): break
    else: raise RuntimeError(("rational certificate failed",z.fun))
    d=lcm(*(q.denominator for q in x if q))
    law=[str(q/value) for q in x[:nq]]
    if universal:
        print("universal optimum",str(value),"normalized corner mass PER mask of each size",law,
              "primal denominator",d,"positive variables",sum(map(bool,x)),flush=True)
    else:
        Wscale=lcm(*(q.denominator for q in w)); wi=[int(q*Wscale) for q in w]
        div=gcd(*wi); wi=[a//div for a in wi]
        off=4; tables=[]
        for _,_,ms,ts,inside in ds:
            tb=[-1]*8
            for m,t in zip(ms,ts):
                tb[t]=max(tb[t],sum(wi[off+i] for i in bits(m)))
            assert min(tb)>=0
            tables.append(tb); off+=len(inside)
        assert off==len(wi)
        A=max(sum(wi[i] for i in bits(m))+sum(tb[trace(m,f)] for tb,f in zip(tables,faces))
              for m in range(16))
        W=sum(wi)
        assert F(W,A)==value
        return value,(W,A,3*W-7*A),law,d
    return value

un=solve([(h,p) for h,ps in tiles.items() for p in ps],True)
assert F(16,7)<=un<=F(7,3)
if un==F(16,7):
    print("Every four-tile P/N assignment is exactly 16/7; every assembly contains one full tile.")
else:
    rng=random.Random(632911)
    tags=[(h,p) for h,ps in orders.items() for p in ps]
    tests=[(z,)*4 for z in tags]+[tuple(rng.choices(tags,k=4)) for i in range(96)]
    hist=Counter(); best=F(0); start=time.monotonic()
    for j,case in enumerate(tests):
        v,cert,law,d=solve(case)
        hist[v]+=1
        if v>best:
            best=v
            print("record",j,case,"exact",str(v),"W,A,margin",cert,
                  "corner law on 0..15",law,"primal denominator",d,flush=True)
        if time.monotonic()-start>200: break
    print("individual assemblies",sum(hist.values()),"optima",[(str(v),n) for v,n in sorted(hist.items())],
          "vs universal upper bound",str(un),flush=True)
```
