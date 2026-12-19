```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import gcd, lcm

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
parents = [nx.from_graph6_bytes(s.encode()) for s in codes]
for L in (12,16):
    G = nx.Graph()
    for i in range(L):
        G.add_edges_from([(i,(i+1)%L),(i,L+i),(L+i,L+(i+2)%L)])
    parents.append(G)

H, bd, autos, layouts, bottlenecks = {}, {}, {}, [], []
for pid,P in enumerate(parents):
    ok,E = nx.check_planarity(P)
    assert ok
    fs = list(nx.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
    def after(a,b):
        s = list(E.neighbors_cw_order(a))
        j = s.index(b)
        return s[j+1:] + s[:j]
    for u,v in sorted(tuple(sorted(e)) for e in P.edges):
        if (u,v)!=min(tuple(sorted((f[u],f[v]))) for f in fs): continue
        d = pid,u,v
        V = sorted(set(P)-{u,v})
        J = H[d] = nx.relabel_nodes(P.subgraph(V),dict(zip(V,range(len(V)))),copy=True)
        s = bd[d] = tuple(V.index(x) for x in after(u,v)+after(v,u))
        gs = autos[d] = list(nx.isomorphism.GraphMatcher(J,J).isomorphisms_iter())
        ts = set()
        for seq in (s,s[::-1]):
            for h in range(4):
                a,b,c,e = seq[h:]+seq[:h]
                ts.add(min(tuple(g[x] for x in (a,b,e,c)) for g in gs))
        for t in sorted(ts):
            layouts.append((d,t))
            K = J.copy()
            K.add_edges_from([(-1,t[0]),(-1,t[1]),(-2,t[2]),(-2,t[3])])
            paths = list(nx.node_disjoint_paths(K,-1,-2))
            if len(paths)!=2:
                bottlenecks.append((d,t))
            else:
                assert {(p[1],p[-2]) for p in paths}=={(t[0],t[2]),(t[1],t[3])}
assert len(layouts)==787 and len(bottlenecks)==1
A, = bottlenecks

# In every railed patch, connectedness supplies a path between the two
# tracks, internally disjoint from both. Contracting tracks and these
# rungs gives a Möbius ladder after an odd number of twists, nonplanar
# for at least three rungs. Test all partners of the sole exception.
def canonical(d,t):
    return min(tuple(g[x] for x in t) for g in autos[d])
def key(pair):
    orbit = []
    for flip in (0,1):
        for rev in (0,1):
            s = []
            for d,t in pair:
                if flip: t = (t[1],t[0],t[3],t[2])
                if rev: t = t[2:]+t[:2]
                s.append((d,canonical(d,t)))
            orbit.append(tuple(sorted(s)))
    return min(orbit)

groups = Counter()
for d,t in layouts:
    groups[key((A,(d,t[:2]+t[2:][::-1])))] += 1
print("unrailed layout",A,"exceptional twisted alternating groups",len(groups),
      "layout pairs",sum(groups.values()),flush=True)

def build(pair,k):
    blocks = pair*k
    off = np.cumsum([0]+[len(H[d]) for d,t in blocks]).tolist()
    G = nx.Graph()
    G.add_nodes_from(range(off[-1]))
    for j,(d,t) in enumerate(blocks):
        G.add_edges_from((off[j]+a,off[j]+b) for a,b in H[d].edges)
        h = (j+1)%len(blocks)
        for i in range(2):
            G.add_edge(off[j]+t[2+i],off[h]+blocks[h][1][i])
    assert nx.is_connected(G) and nx.number_of_selfloops(G)==0
    assert all(v==3 for _,v in G.degree) and not any(nx.triangles(G).values())
    return G

def to_int(xs):
    a = [F(float(x)).limit_denominator(10**7) for x in xs]
    den = lcm(*(x.denominator for x in a))
    W = [int(x*den) for x in a]
    g = gcd(*W)
    assert g>0 and min(W)>=0
    return tuple(x//g for x in W)

@cache
def raw(d):
    J = H[d]
    rows = []
    for m in range(16):
        S = [v for i,v in enumerate(bd[d]) if m>>i&1]
        if any(J.has_edge(a,b) for a,b in combinations(S,2)): continue
        free = set(J)-set(bd[d])
        for v in S: free.difference_update(J[v])
        cs = nx.find_cliques(nx.complement(J.subgraph(free))) if free else [()]
        for c in cs:
            s = tuple(S)+tuple(c)
            assert all(not J.has_edge(a,b) for a,b in combinations(s,2))
            rows.append((m,s))
    return rows

@cache
def local(dt):
    d,t = dt
    p = tuple(bd[d].index(v) for v in t)
    perm = [sum((m>>b&1)<<j for j,b in enumerate(p)) for m in range(16)]
    return [(perm[m],s) for m,s in raw(d)]

def sparse(z,shape):
    r,c,v = zip(*z)
    return coo_matrix((np.array(v,np.int64),(r,c)),shape=shape).tocsc()

def flow(pair,k):
    blocks = [local(dt) for dt in pair]
    masks = [sorted({m for m,s in block}) for block in blocks]
    n = [len(H[d]) for d,t in pair]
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
def transfer(dt,W):
    T = {}
    for m,S in local(dt):
        z = sum(W[v] for v in S)
        for p in range(4):
            if not(p&m&3):
                key = p,m>>2
                T[key] = max(T.get(key,-1),z)
    return T
def weighted(pair,k,W):
    n = len(H[pair[0][0]])
    tabs = [transfer(pair[0],W[:n]),transfer(pair[1],W[n:])]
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
    M = sp.Matrix(D[sel].tolist()).to_DM()
    bb = sp.Matrix([int(b[i]) for i in sel]).to_DM().convert_to(M.domain)
    if not M.det(): return False
    num,den = M.solve_den(bb)
    return verified([F(int(v),int(den)) for v in num.to_Matrix()])

def optimize(pair,k):
    E,U = flow(pair,k)
    n,N = U.shape
    lp = linprog(np.r_[np.zeros(N),-1],A_eq=hstack([E,csc_matrix((E.shape[0],1))]),
                 b_eq=np.r_[1,np.zeros(E.shape[0]-1)],
                 A_ub=hstack([U,csc_matrix(np.full((n,1),k))]),b_ub=np.zeros(n),
                 method='highs-ds')
    assert lp.success
    W = to_int(-lp.ineqlin.marginals)
    q = F(weighted(pair,k,W),k*sum(W))
    assert abs(float(q)-lp.x[-1])<1e-8 and certify(E,U,q,k,lp.x[:-1]),(pair,k,q)
    return q,W

def independent_check(G,w):
    adj = [sum(1<<j for j in G[i]) for i in G]
    @cache
    def mw(S):
        if not S: return 0
        C=P=S&-S
        while P:
            b=P&-P; P-=b
            more=adj[b.bit_length()-1]&S&~C; C|=more; P|=more
        if C!=S: return mw(C)+mw(S^C)
        v=max((i for i in G if S>>i&1),key=lambda i:(adj[i]&S).bit_count())
        R=S^(1<<v)
        return max(mw(R),w[v]+mw(R&~adj[v]))
    return mw(sum(1<<i for i,a in enumerate(w) if a))

hist = Counter()
best = {}
for pair,count in sorted(groups.items()):
    base = None
    for k in (3,5,7):
        G = build(pair,k)
        if not nx.check_planarity(G)[0]:
            hist[k,'nonplanar'] += count
            continue
        if nx.is_bipartite(G):
            q = F(1,2)
            W = None
        else:
            if base is None: base = optimize(pair,1)
            q,W = base
            if F(weighted(pair,k,W),k*sum(W))!=q:
                q,W = optimize(pair,k)
        hist[k,str(q)] += count
        if k not in best or q<best[k][0]: best[k] = (q,pair,W)
        if q<F(3,8):
            w = W*k
            z = independent_check(G,w)
            assert F(z,sum(w))==q and 8*z<3*sum(w)
            print("COUNTEREXAMPLE:",sorted(G.edges()),w,z,flush=True)
            raise SystemExit
assert all(sum(n for (j,q),n in hist.items() if j==k)==787 for k in (3,5,7))
print("one-twist alternating layouts involving the bottleneck, exact:",sorted(hist.items()))
for k,(q,pair,W) in best.items():
    print("minimum",k,str(q),pair,"motif weights",W)
```
