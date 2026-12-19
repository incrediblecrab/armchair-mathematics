```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm
from time import monotonic

import networkx as nx
import numpy as np
import sympy as sp
from scipy.linalg import qr
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csc_matrix, hstack, vstack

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
seven = {(4,0,1),(13,6,7),(13,6,12),(13,7,10),(13,12,15),
         (14,4,14),(15,10,15),(17,0,1),(17,2,3)}
patches, bd, aut, ub, layouts = {}, {}, {}, {}, []
for pid,code in enumerate(codes):
    P = nx.from_graph6_bytes(code.encode())
    ok,E = nx.check_planarity(P)
    assert ok
    autos = list(nx.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
    for u,v in sorted(tuple(sorted(e)) for e in P.edges):
        if (u,v)!=min(tuple(sorted((f[u],f[v]))) for f in autos): continue
        d = pid,u,v
        V = sorted(set(P)-{u,v})
        H = nx.relabel_nodes(P.subgraph(V),dict(zip(V,range(len(V)))),copy=True)
        if not nx.is_bipartite(H) and d not in seven: continue
        patches[d] = H
        ub[d] = F(3,7) if d in seven else F(1,2)
        def after(x,y):
            s = list(E.neighbors_cw_order(x)); i = s.index(y)
            return s[i+1:]+s[:i]
        s = bd[d] = tuple(V.index(x) for x in after(u,v)+after(v,u))
        fs = aut[d] = list(nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
        ls = set()
        for seq in (s,s[::-1]):
            for i in range(4):
                a,b,c,e = seq[i:]+seq[:i]
                ls.add(min(tuple(f[x] for x in (a,b,e,c)) for f in fs))
        layouts.extend((d,t) for t in sorted(ls))
assert len(layouts)==136

@cache
def transform(dt,f,r):
    d,t = dt
    if f: t = (t[1],t[0],t[3],t[2])
    if r: t = t[2:]+t[:2]
    return d,min(tuple(g[x] for x in t) for g in aut[d])
def key(a,b):
    return min(tuple(sorted((transform(a,f,r),transform(b,f,r))))
               for f,r in product(range(2),repeat=2))
groups = Counter(key(a,b) for a,b in combinations_with_replacement(layouts,2))
print("remaining above-2/5 local upper bounds:",len(layouts),"layouts,",
      sum(groups.values()),"pairs,",len(groups),"symmetry groups",flush=True)

@cache
def raw(d):
    H = patches[d]
    out = []
    for m in range(16):
        S = [v for i,v in enumerate(bd[d]) if m>>i&1]
        if any(H.has_edge(a,b) for a,b in combinations(S,2)): continue
        free = set(H)-set(bd[d])
        for v in S: free.difference_update(H[v])
        cs = nx.find_cliques(nx.complement(H.subgraph(free))) if free else [()]
        for c in cs:
            s = tuple(S)+tuple(c)
            assert all(not H.has_edge(a,b) for a,b in combinations(s,2))
            out.append((m,s))
    return out

@cache
def local(dt):
    d,t = dt
    ix = [bd[d].index(v) for v in t]
    perm = [sum((m>>b&1)<<j for j,b in enumerate(ix)) for m in range(16)]
    return [(perm[m],s) for m,s in raw(d)]

def sparse(z,shape):
    r,c,v = zip(*z)
    return coo_matrix((np.array(v,np.int64),(r,c)),shape=shape).tocsc()

def flow(pair,k):
    blocks = [local(dt) for dt in pair]
    masks = [sorted({m for m,s in block}) for block in blocks]
    n = [len(patches[d]) for d,t in pair]
    children = {1:(-1,-2)}
    def split(h):
        if h not in children:
            a = h//2
            split(a); split(h-a); children[h] = (a,h-a)
    split(k)
    @cache
    def prod(h,p,r):
        if h<0: return tuple(m for m in masks[-h-1] if m>>2==r and not(p&m&3))
        a,b = children[h]
        return tuple(j for j in range(4) if prod(a,p,j) and prod(b,j,r))
    index = {('total',):0}; ee = []; uu = []; nc = 0
    def col(entries,vs=()):
        nonlocal nc
        for name,val in entries:
            if name not in index: index[name] = len(index)
            ee.append((index[name],nc,val))
        uu.extend((v,nc,-1) for v in vs)
        nc += 1
    @cache
    def expand(h,p,r):
        node = (h,p,r)
        for j in prod(h,p,r):
            if h<0:
                col([(node,1),(('mask',-h-1,j),-1)])
            else:
                a,b = children[h]
                col([(node,1),((a,p,j),-1),((b,j,r),-1)])
                expand(a,p,j); expand(b,j,r)
    for p in range(4):
        if prod(k,p,p):
            col([(('total',),1),((k,p,p),-1)])
            expand(k,p,p)
    for j,block in enumerate(blocks):
        for m,s in block:
            mk = ('mask',j,m)
            if mk in index: col([(mk,1)],(v+j*n[0] for v in s))
    return sparse(ee,(len(index),nc)),sparse(uu,(sum(n),nc))

@cache
def table(dt,W):
    T = {}
    for m,S in local(dt):
        z = sum(W[v] for v in S)
        for p in range(4):
            if not(p&m&3):
                key = p,m>>2
                T[key] = max(T.get(key,-1),z)
    return T
def weighted(pair,k,W):
    n = len(patches[pair[0][0]])
    tabs = [table(pair[0],W[:n]),table(pair[1],W[n:])]
    dp = {(a,a):0 for a in range(4)}
    for T in tabs*k:
        nxt = {}
        for (start,p),val in dp.items():
            for r in range(4):
                if (p,r) in T:
                    j = start,r
                    nxt[j] = max(nxt.get(j,-1),val+T[p,r])
        dp = nxt
    return max(v for (s,r),v in dp.items() if s==r)

def integerize(xs):
    a = [F(float(x)).limit_denominator(10**7) for x in xs]
    den = lcm(*(x.denominator for x in a))
    W = [int(x*den) for x in a]
    g = gcd(*W)
    assert g>0 and min(W)>=0
    return tuple(x//g for x in W)

def certify(E,U,q,k,x):
    ix = np.flatnonzero(x>1e-11)
    D = vstack([E[:,ix],U[:,ix]*q.denominator]).toarray().astype(np.int64)
    R = E.shape[0]
    b = np.r_[1,np.zeros(R-1,np.int64),np.full(U.shape[0],-k*q.numerator,np.int64)]
    def verified(y):
        if not y or min(y)<0: return False
        den = lcm(*(v.denominator for v in y))
        v = D.astype(object) @ np.array([int(a*den) for a in y],dtype=object)
        return all(v[i]==int(b[i])*den for i in range(R)) and all(
            v[i]<=int(b[i])*den for i in range(R,len(b)))
    for lim in (10000,10**6,10**8):
        if verified([F(float(a)).limit_denominator(lim) for a in x[ix]]): return True
    active = np.r_[np.arange(R),R+np.flatnonzero(np.abs(D[R:]@x[ix]-b[R:])<1e-7)]
    if len(active)<len(ix): return False
    piv = qr(D[active].T.astype(float),pivoting=True,mode='economic')[2][:len(ix)]
    sel = active[piv]
    A = sp.Matrix(D[sel].tolist()).to_DM()
    bb = sp.Matrix([int(b[i]) for i in sel]).to_DM().convert_to(A.domain)
    if not A.det(): return False
    num,den = A.solve_den(bb)
    return verified([F(int(v),int(den)) for v in num.to_Matrix()])

def optimize(pair,k):
    E,U = flow(pair,k)
    n,N = U.shape
    lp = linprog(np.r_[np.zeros(N),-1],A_eq=hstack([E,csc_matrix((E.shape[0],1))]),
                 b_eq=np.r_[1,np.zeros(E.shape[0]-1)],
                 A_ub=hstack([U,csc_matrix(np.full((n,1),k))]),b_ub=np.zeros(n),
                 method='highs-ds')
    assert lp.success
    W = integerize(-lp.ineqlin.marginals)
    q = F(weighted(pair,k,W),k*sum(W))
    assert abs(float(q)-lp.x[-1])<1e-8 and certify(E,U,q,k,lp.x[:-1]), (pair,k,q)
    return q,W

def graph(pair,k):
    seq = pair*k
    off = np.cumsum([0]+[len(patches[d]) for d,t in seq]).tolist()
    G = nx.Graph()
    G.add_nodes_from(range(off[-1]))
    for j,(d,t) in enumerate(seq):
        G.add_edges_from((off[j]+a,off[j]+b) for a,b in patches[d].edges)
        h = (j+1)%len(seq)
        for i in range(2): G.add_edge(off[j]+t[2+i],off[h]+seq[h][1][i])
    return G

hist = Counter()
methods = Counter()
t0 = monotonic()
for idx,(pair,mult) in enumerate(sorted(groups.items())):
    J = graph(pair,1)
    assert all(v==3 for _,v in J.degree) and not any(nx.triangles(J).values())
    assert nx.check_planarity(J)[0]
    upper = min(ub[d] for d,t in pair)
    if nx.is_bipartite(J):
        q0 = F(1,2)
        assert q0==upper
    else:
        q0,W0 = optimize(pair,1)
    for k in (3,5,7):
        if q0==upper:
            q = q0
            methods['base equals patch upper'] += mult
        elif F(weighted(pair,k,W0),k*sum(W0))==q0:
            q = q0
            methods['base and closed weight match'] += mult
        else:
            q,W = optimize(pair,k)
            methods['closed LP'] += mult
        # Run 3 gave a 5:2 closed coloring for every pair in this stratum.
        assert F(2,5)<=q<=upper
        hist[k,str(q)] += mult
    if (idx+1)%500==0:
        print("groups complete",idx+1,"seconds",int(monotonic()-t0),flush=True)
print("exact high-upper alternating histogram:",sorted(hist.items()))
print("proof types:",dict(methods))
assert all(sum(n for (j,q),n in hist.items() if j==k)==9316 for k in (3,5,7))
```
