```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import lcm

import networkx as nx
import numpy as np
import sympy as sp
from scipy.linalg import qr
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

# These are all the partner parents for which run 6 left any hard pair open.
codes = {
    9:'Ohe?IC?GG@?JCG?a??WW@', 12:'Ol_IG_@?GAcO?H?C@@GGE',
    15:'Ol`G_C@?hA?C?D?@@?WGQ', 20:'Or?GHCHO??`@?D@AOOG`C'}
parents = {p:nx.from_graph6_bytes(s.encode()) for p,s in codes.items()}
for p,L in ((21,12),(22,16)):
    G=nx.Graph()
    for i in range(L):
        G.add_edges_from([(i,(i+1)%L),(i,L+i),(L+i,L+(i+2)%L)])
    parents[p]=G

def patches():
    for pid,G in parents.items():
        ok,E=nx.check_planarity(G)
        assert ok
        aut=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
        def after(v,u):
            s=list(E.neighbors_cw_order(v))
            i=s.index(u)
            return s[i+1:]+s[:i]
        for u,v in sorted(tuple(sorted(e)) for e in G.edges):
            if (u,v)!=min(tuple(sorted((f[u],f[v]))) for f in aut): continue
            V=sorted(set(G)-{u,v})
            H=nx.relabel_nodes(G.subgraph(V),dict(zip(V,range(len(V)))),copy=True)
            bd=tuple(V.index(x) for x in after(u,v)+after(v,u))
            autos=list(nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
            ts=set()
            for s in (bd,bd[::-1]):
                for i in range(4):
                    a,b,c,d=s[i:]+s[:i]
                    ts.add(min(tuple(f[x] for x in (a,b,d,c)) for f in autos))
            sym={tuple(bd.index(f[v]) for v in bd) for f in autos}
            yield (pid,u,v),H,bd,sorted(ts),sym

def local_rows(H,bd):
    ans=[]
    for m in range(16):
        S=[v for i,v in enumerate(bd) if m>>i&1]
        if any(H.has_edge(a,b) for a,b in combinations(S,2)): continue
        free=set(H)-set(bd)
        for v in S: free.difference_update(H[v])
        cs=nx.find_cliques(nx.complement(H.subgraph(free))) if free else [()]
        for c in cs:
            s=tuple(S)+tuple(c)
            assert all(not H.has_edge(a,b) for a,b in combinations(s,2))
            ans.append((m,s))
    return ans

@cache
def mapping(p):
    return tuple(sum(((m>>i)&1)<<j for j,i in enumerate(p)) for m in range(16))

def reindex(h,p):
    return tuple(h[i] for i in mapping(tuple(p.index(j) for j in range(4))))

def fractions(x):
    return [F(float(a)).limit_denominator(10**7) for a in x]

def counts(h):
    den=lcm(*(x.denominator for x in h))
    return tuple(int(den*x) for x in h)

def tight(H,bd):
    sets=list(nx.find_cliques(nx.complement(H)))
    B=np.array([[int(v in s) for v in range(len(H))] for s in sets],dtype=np.int8)
    lp=linprog(-np.ones(len(H)),A_ub=B,b_ub=np.ones(len(B)),method="highs-ds")
    assert lp.success
    W=counts(fractions(lp.x))
    Z=max(sum(W[v] for v in s) for s in sets)
    assert min(W)>=0 and F(Z,sum(W))==F(11,28)
    rows=[(m,s) for m,s in local_rows(H,bd) if sum(W[v] for v in s)==Z]
    B=np.array([[int(v in s) for m,s in rows] for v in range(len(H))],dtype=np.int8)
    mask=np.array([m for m,s in rows])
    rng=np.random.default_rng(7461)
    laws=set()
    for c in [np.zeros(16),*np.eye(16),*(-np.eye(16)),*rng.integers(-20,21,size=(96,16))]:
        lp=linprog(c[mask],A_eq=np.ones((1,len(rows))),b_eq=[1],
                   A_ub=-B,b_ub=np.full(len(H),-11/28),method="highs-ds")
        assert lp.success
        ix=np.flatnonzero(lp.x>1e-10)
        vals=fractions(lp.x[ix])
        if sum(vals)!=1 or min(vals)<0: continue
        cover=[F(0)]*len(H)
        h=[F(0)]*16
        for a,i in zip(vals,ix):
            m,s=rows[i]
            h[m]+=a
            for v in s: cover[v]+=a
        if min(cover)>=F(11,28): laws.add(counts(h))
    assert laws
    return tuple(sorted(laws))

ps=list(patches())
laws={}
hard={}
for d,H,bd,ts,sym in ps:
    if d[0]!=22: continue
    laws[d]=tight(H,bd)
    for t in ts:
        # Coordinates now refer to the B ports hit by one A if its row
        # were copied everywhere: (A.R0,A.R1,A.L0,A.L1).
        p=tuple(bd.index(v) for v in t[2:]+t[:2])
        hard[d,t]=tuple(sorted(reindex(h,p) for h in laws[d]))
print("hard descriptors and exact local law counts:",
      [(d,len(hs)) for d,hs in laws.items()],flush=True)

# Choose three possibly repeated A terminal masks exchangeably. Color the
# cycle of A sites properly with three labels. Each site has the one-slot
# law; the ends of EVERY edge, including the closing edge, have the same
# ordered two-distinct-slot law. A B site combines one half from each end.
# Conditional on masks, use the certified local independent-row laws.
@cache
def triples(hs,s):
    active=[m for m in range(16) if any(h[m] for h in hs)]
    result=[]
    for t in combinations_with_replacement(active,3):
        a=Counter(t)
        f=Counter((x&s)|(y&(15^s)) for i,x in enumerate(t) for j,y in enumerate(t) if i!=j)
        assert sum(f.values())==6
        result.append((a,f))
    return result

def certificate(A,b,E,lp):
    # A includes equalities first and then >= inequalities; integer data.
    ix=np.flatnonzero(lp.x>1e-11)
    M=A[:,ix].toarray().astype(np.int64)
    def verify(y):
        if not y or min(y)<0: return False
        den=lcm(*(v.denominator for v in y))
        z=M.astype(object)@np.array([int(v*den) for v in y],dtype=object)
        rhs=[int(v)*den for v in b]
        return all(z[i]==rhs[i] for i in range(E)) and all(
            z[i]>=rhs[i] for i in range(E,len(rhs)))
    y=fractions(lp.x[ix])
    if verify(y): return True
    active=np.r_[np.arange(E), E+np.flatnonzero(np.abs(M[E:]@lp.x[ix]-b[E:])<1e-7)]
    if len(active)<len(ix): return False
    piv=qr(M[active].T.astype(float),pivoting=True,mode='economic')[2][:len(ix)]
    sel=active[piv]
    D=sp.Matrix(M[sel].tolist()).to_DM()
    if not D.det(): return False
    rhs=sp.Matrix([int(b[i]) for i in sel]).to_DM().convert_to(D.domain)
    num,den=D.solve_den(rhs)
    y=[F(int(v),int(den)) for v in num.to_Matrix()]
    return verify(y)

def check(hs,s,local,n,hardB):
    # Integer LP: triple coefficient is probability / 6; local-law
    # coefficient is probability divided by its integer law total.
    tr=triples(hs,s)
    rr,cc,vv=[],[],[]
    nc=0
    def add(entries):
        nonlocal nc
        for row,v in entries:
            if v: rr.append(row); cc.append(nc); vv.append(v)
        nc+=1
    # Row 0 normalizes; 1..16 balance A; 17..32 balance forbidden
    # B masks; 33..48 balance selected B masks; remaining rows cover B.
    for a,f in tr:
        add([(0,6)]+[(1+m,2*v) for m,v in a.items()]+[(17+m,v) for m,v in f.items()])
    for h in hs: add([(1+i,-x) for i,x in enumerate(h)])
    possible={i for _,f in tr for i in f}
    allowed=({i for h in hardB for i,x in enumerate(h) if x} if hardB
             else {m for m,S in local})
    for f in possible:
        for m in allowed:
            if not f&m: add([(17+f,-1),(33+m,1)])
    if hardB:
        for h in hardB: add([(33+i,-v) for i,v in enumerate(h)])
        n=0
    else:
        for m,S in local: add([(33+m,-1)]+[(49+v,28) for v in S])
    A=coo_matrix((vv,(rr,cc)),shape=(49+n,nc),dtype=np.int64).tocsc()
    b=np.array([1]+[0]*48+[11]*n,dtype=np.int64)
    lp=linprog(np.zeros(nc),A_eq=A[:49],b_eq=b[:49],
               A_ub=-A[49:] if n else None,b_ub=-b[49:] if n else None,method='highs-ds')
    if lp.status==2: return "restricted infeasible"
    assert lp.success,lp.message
    return "exact 11/28" if certificate(A,b,49,lp) else "not reconstructed"

tot=Counter()
miss=[]
calls=Counter()
for desc,H,bd,ts,sym in ps:
    local=[] if desc[0]==22 else local_rows(H,bd)
    memo={}
    for t in ts:
        p=tuple(t.index(v) for v in bd)
        for a,hs in hard.items():
            b=(desc,t)
            if desc[0]==22 and b<a: continue
            # Canonicalize in the B patch. Exchanging the two halves is
            # harmless because the ordered pair of slots is exchangeable.
            def image(f):
                comp=tuple(p[i] for i in f)
                mask=mapping(comp)[3]
                return tuple(sorted(reindex(h,comp) for h in hs)),min(mask,15^mask)
            # If B is hard, selected-law library might not be aut-invariant.
            # Complete its orbit before identifying equivalent inputs.
            bh=tuple(sorted({reindex(h,f) for h in laws[desc] for f in sym})) if desc in laws else ()
            key=min(image(f) for f in sym)
            if key not in memo:
                memo[key]=check(*key,local,len(H),bh)
                calls[memo[key]]+=1
            r=memo[key]
            tot[desc[0],r]+=1
            if r!="exact 11/28": miss.append((a,b,r))
    if desc[0]>=21:
        print("finished",desc,"misses so far",len(miss),flush=True)
print("alternate pairs per k, results for partner parents revisited:",sorted(tot.items()))
print("distinct LP outcomes:",dict(calls))
print("unresolved by pair of deleted edges:",sorted(Counter(
    (a[0],b[0],r) for a,b,r in miss).items()))
print("actual unresolved descriptors, first 40:",miss[:40])
```
