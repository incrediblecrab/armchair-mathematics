```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import gcd, lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, hstack, vstack

codes = [
    'IqMAHGQAW','Gr`HOk','Kl_GICW@GCcH','Kr?GHCXQ?GoP',
    'Ml_GGD@E?G_P?PGG_','Ml_IG_@?GQcC@C?`_','Ml`G?C@CgA?PAIH@?',
    'Ml`G_C@?hA?CAD@B?','Mr?GGC`EIO?`?`_O_','Ohe?IC?GG@?JCG?a??WW@',
    'Ol_GGC@OGo?`?`?O_CH?`','Ol_IG_@?GAcC?CAA__OCH',
    'Ol_IG_@?GAcO?H?C@@GGE','Ol`G?C@CgA?@?`?I@?hGC',
    'Ol`G?C@CgA?P?I?@@?XGA','Ol`G_C@?hA?C?D?@@?WGQ',
    'Or?GGC@AIO?`?`_OcC?_`','Or?GGC@GGoh?@@?__GK@@',
    'Or?GGC`EI??@@@AAoG?CH','Or?GGC`EIO?@@@?@OGGCE',
    'Or?GHCHO??`@?D@AOOG`C']
parents = [nx.from_graph6_bytes(s.encode()) for s in codes]
for L in (12,16):
    G = nx.Graph()
    for i in range(L):
        G.add_edges_from([(i,(i+1)%L),(i,L+i),(L+i,L+(i+2)%L)])
    parents.append(G)

def patches():
    for pid,G in enumerate(parents):
        ok,E=nx.check_planarity(G)
        assert ok
        aut=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
        def after(v,u):
            s=list(E.neighbors_cw_order(v))
            i=s.index(u)
            return s[i+1:]+s[:i]
        for u,v in sorted(tuple(sorted(e)) for e in G.edges):
            if (u,v)!=min(tuple(sorted((f[u],f[v]))) for f in aut):
                continue
            V=sorted(set(G)-{u,v})
            H=nx.relabel_nodes(G.subgraph(V),dict(zip(V,range(len(V)))),copy=True)
            bd=tuple(V.index(x) for x in after(u,v)+after(v,u))
            autos=list(nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
            layouts=set()
            for s in (bd,bd[::-1]):
                for i in range(4):
                    a,b,c,d=s[i:]+s[:i]
                    layouts.add(min(tuple(f[x] for x in (a,b,d,c)) for f in autos))
            yield (pid,u,v),H,bd,sorted(layouts),autos

def primitive(x):
    g=gcd(*x)
    assert g>0
    return tuple(i//g for i in x)

def integerize(xs):
    a=[F(float(x)).limit_denominator(10**7) for x in xs]
    d=lcm(*(x.denominator for x in a))
    return primitive([int(x*d) for x in a])

@cache
def perm_indices(p):
    return tuple(sum(((m>>i)&1)<<j for j,i in enumerate(p)) for m in range(16))

def reindex(h,p):
    ix=perm_indices(p)
    a=[0]*16
    for m in range(16):
        a[ix[m]]=h[m]
    return tuple(a)

def tight_laws(H,bd):
    n=len(H)
    maximal=list(nx.find_cliques(nx.complement(H)))
    B=np.array([[int(v in s) for v in range(n)] for s in maximal],dtype=np.int8)
    lp=linprog(-np.ones(n),A_ub=B,b_ub=np.ones(len(B)),method="highs-ds")
    assert lp.success
    W=integerize(lp.x)
    z=max(sum(W[v] for v in s) for s in maximal)
    assert min(W)>=0 and F(z,sum(W))==F(11,28)
    rows, masks=[],[]
    for m in range(16):
        s=[v for i,v in enumerate(bd) if m>>i&1]
        if any(H.has_edge(a,b) for a,b in combinations(s,2)): continue
        free=set(H)-set(bd)
        for v in s: free.difference_update(H[v])
        cs=nx.find_cliques(nx.complement(H.subgraph(free))) if free else [()]
        for c in cs:
            S=s+list(c)
            if sum(W[v] for v in S)==z:
                assert all(not H.has_edge(a,b) for a,b in combinations(S,2))
                rows.append(sum(1<<v for v in S))
                masks.append(m)
    B=np.array([[(s>>v)&1 for s in rows] for v in range(n)],dtype=np.int8)
    masks=np.array(masks)
    rng=np.random.default_rng(7461)
    dirs=[np.zeros(16),*np.eye(16),*(-np.eye(16)),*rng.integers(-20,21,size=(96,16))]
    laws=set()
    for direction in dirs:
        lp=linprog(direction[masks],A_eq=np.ones((1,len(rows))),b_eq=[1],
                   A_ub=-B,b_ub=np.full(n,-11/28),method="highs-ds")
        assert lp.success
        ix=np.flatnonzero(lp.x>1e-10)
        cnt=integerize(lp.x[ix])
        D=sum(cnt)
        if min(cnt)<0 or any(28*sum(c*int(B[v,i]) for c,i in zip(cnt,ix))<11*D
                            for v in range(n)): continue
        h=[0]*16
        for c,i in zip(cnt,ix): h[masks[i]]+=c
        laws.add(primitive(h))
    assert laws
    return laws

# Condition on all A rows first. Each B sees the right ports of one A
# and the left ports of the next A, including the wraparound pair.
# With probability chosen globally, sample either identical A rows or
# independent A rows. For k>=2 the latter two neighbors are distinct.
def forbidden_laws(hs):
    caps=set()
    for h in hs:
        caps.add(reindex(h,(2,3,0,1)))
        left=[sum(h[m] for m in range(16) if (m&3)==i) for i in range(4)]
        right=[sum(h[m] for m in range(16) if (m>>2)==i) for i in range(4)]
        caps.add(primitive([right[m&3]*left[m>>2] for m in range(16)]))
    return tuple(sorted(caps))

patchlist=list(patches())
hard={}
for desc,H,bd,ls,_ in patchlist:
    if desc[0]!=22: continue
    laws=tight_laws(H,bd)
    for t in ls:
        hard[desc,t]=forbidden_laws({reindex(h,tuple(bd.index(v) for v in t)) for h in laws})
assert len(hard)==12
print("distinct forbidden-law libraries for twelve hard layouts:",
      sorted(Counter(hard.values()).values()),flush=True)

def conditional_rows(H,bd):
    rows=[]
    for m in range(16):
        free=set(H)-{v for i,v in enumerate(bd) if m>>i&1}
        cs=nx.find_cliques(nx.complement(H.subgraph(free))) if free else [()]
        for S in cs:
            assert all(not H.has_edge(a,b) for a,b in combinations(S,2))
            assert not any(v in S and m>>i&1 for i,v in enumerate(bd))
            rows.append((m,tuple(S)))
    return rows

def complete_law(rows,n,caps):
    # Variables are nonnegative coefficients on the integer capacity
    # vectors (each normalized by the LP), and joint row probabilities.
    # Maximize the least B marginal, avoiding a degenerate feasibility LP.
    masks=sorted({m for m in range(16) if any(h[m] for h in caps)})
    rows=[(m,S) for m,S in rows if m in masks]
    R,J=len(rows),len(caps)
    Mr=np.zeros((len(masks),R),dtype=np.int8)
    B=np.zeros((n,R),dtype=np.int8)
    for i,(m,S) in enumerate(rows):
        Mr[masks.index(m),i]=1
        B[list(S),i]=1
    ds=[sum(h) for h in caps]
    P=np.array([[h[m]/d for h,d in zip(caps,ds)] for m in masks])
    eq=vstack([hstack([csc_matrix(Mr),csc_matrix(-P),csc_matrix((len(masks),1))]),
               csc_matrix(np.array([[0]*R+[1]*J+[0]]))],format='csc')
    ub=hstack([csc_matrix(-B),csc_matrix((n,J)),csc_matrix(np.ones((n,1)))],format='csc')
    lp=linprog([0]*(R+J)+[-1],A_ub=ub,b_ub=np.zeros(n),A_eq=eq,
               b_eq=[0]*len(masks)+[1],method='highs-ds')
    assert lp.success
    # Neither a rounded equality nor a failure is reported as an optimum.
    if -lp.fun<11/28-1e-8: return "below in restricted model"
    ix=np.flatnonzero(lp.x[:R]>1e-10)
    jx=np.flatnonzero(lp.x[R:R+J]>1e-10)
    for lim in (10**5,10**7,10**9):
        x=[F(float(lp.x[i])).limit_denominator(lim) for i in ix]
        y=[F(float(lp.x[R+j])).limit_denominator(lim) for j in jx]
        if sum(x)!=1 or sum(y)!=1 or min(x+y)<0: continue
        use=[F(0)]*16
        cover=[F(0)]*n
        for a,i in zip(x,ix):
            m,S=rows[i]
            use[m]+=a
            for v in S: cover[v]+=a
        if min(cover)<F(11,28): continue
        if all(use[m]==sum(a*F(caps[j][m],ds[j]) for a,j in zip(y,jx)) for m in masks):
            return "exact 11/28"
    return "failed rational reconstruction"

hist=Counter()
miss=Counter()
examples=[]
calls=Counter()
for desc,H,bd,ls,autos in patchlist:
    rows=conditional_rows(H,bd)
    sym={tuple(bd.index(f[v]) for v in bd) for f in autos}
    results={}
    for t in ls:
        into_bd=tuple(t.index(v) for v in bd)
        for a,capacities in hard.items():
            b=(desc,t)
            if desc[0]==22 and b<a: continue
            caps=tuple(reindex(h,into_bd) for h in capacities)
            key=min(tuple(sorted(reindex(h,p) for h in caps)) for p in sym)
            if key not in results:
                results[key]=complete_law(rows,len(H),key)
                calls[results[key]]+=1
            r=results[key]
            hist[r]+=1
            if r!="exact 11/28":
                miss[a[0],desc[0]]+=1
                if len(examples)<10: examples.append((a,b,r))
    if desc[0]>=21:
        print("completed",desc,"cumulative outcomes",dict(hist),flush=True)
assert sum(hist.values())==9378
print("hard-containing alternating assemblies, per k=3,5,7:",dict(hist))
print("distinct LPs:",dict(calls))
print("unresolved by hard edge and other parent:",sorted(miss.items()))
print("first unresolved:",examples)
```
