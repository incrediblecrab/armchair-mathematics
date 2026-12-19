```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import gcd, lcm
from time import monotonic

import networkx as nx
import numpy as np
import sympy as sp
from scipy.linalg import qr
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csc_matrix, hstack, vstack

parents = {9:nx.from_graph6_bytes(b'Ohe?IC?GG@?JCG?a??WW@'),
           20:nx.from_graph6_bytes(b'Or?GHCHO??`@?D@AOOG`C')}
for pid,L in [(21,12),(22,16)]:
    G = nx.Graph()
    for i in range(L):
        G.add_edges_from([(i,(i+1)%L),(i,L+i),(L+i,L+(i+2)%L)])
    parents[pid] = G

@cache
def patch(desc):
    pid,u,v = desc
    P = parents[pid]
    ok,E = nx.check_planarity(P)
    assert ok
    def after(a,b):
        s = list(E.neighbors_cw_order(a))
        j = s.index(b)
        return s[j+1:] + s[:j]
    V = sorted(set(P)-{u,v})
    H = nx.relabel_nodes(P.subgraph(V),dict(zip(V,range(len(V)))),copy=True)
    bd = tuple(V.index(x) for x in after(u,v)+after(v,u))
    aut = [tuple(f[x] for x in range(len(H))) for f in
           nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter()]
    return H,bd,aut

@cache
def canon(d,t):
    return min(tuple(f[x] for x in t) for f in patch(d)[2])

def layouts(d):
    bd = patch(d)[1]
    result = set()
    for s in (bd,bd[::-1]):
        for i in range(4):
            a,b,c,e = s[i:]+s[:i]
            result.add((d,canon(d,(a,b,e,c))))
    return sorted(result)

def pairkey(pair):
    def transform(dt,flip,rev):
        d,t = dt
        if flip: t = (t[1],t[0],t[3],t[2])
        if rev: t = t[2:]+t[:2]
        return d,canon(d,t)
    return min(tuple(sorted(transform(dt,f,r) for dt in pair))
               for f in (0,1) for r in (0,1))

# Do not infer the missing layouts by a single reflection: that
# reflection can stabilize the layout. Enumerate the entire superset
# for each deleted edge, including all 78 hard-hard pairs.
hard = sum((layouts(d) for d in [(22,0,1),(22,0,16),(22,16,18)]),[])
soft = sum((layouts(d) for d in [(9,0,1),(20,0,14),(21,0,1),(21,0,12)]),[])
assert len(hard)==12
pairs = [(a,b) for a in hard for b in soft]
pairs += [(a,b) for i,a in enumerate(hard) for b in hard[i:]]
groups = Counter(map(pairkey,pairs))
print("hard, other, targeted pairs, symmetry groups:",
      len(hard),len(soft),len(pairs),len(groups),flush=True)

def integerize(xs):
    a = [F(float(x)).limit_denominator(10**7) for x in xs]
    den = lcm(*(x.denominator for x in a))
    W = [int(x*den) for x in a]
    g = gcd(*W)
    assert g and min(W)>=0
    return tuple(x//g for x in W)

@cache
def localdata(d):
    H,bd,_ = patch(d)
    W = None
    if d[0]==22:
        maximal = list(nx.find_cliques(nx.complement(H)))
        M = np.zeros((len(maximal),len(H)),np.int8)
        for i,S in enumerate(maximal): M[i,S] = 1
        lp = linprog(-np.ones(len(H)),A_ub=M,b_ub=np.ones(len(M)),method='highs-ds')
        assert lp.success
        W = integerize(lp.x)
        Z = max(sum(W[v] for v in S) for S in maximal)
        assert F(Z,sum(W))==F(11,28)
    rows = []
    for m in range(16):
        S = [v for i,v in enumerate(bd) if m>>i&1]
        if any(H.has_edge(a,b) for a,b in combinations(S,2)): continue
        free = set(H)-set(bd)
        for v in S: free.difference_update(H[v])
        cs = nx.find_cliques(nx.complement(H.subgraph(free))) if free else [()]
        for c in cs:
            s = tuple(S)+tuple(c)
            assert all(not H.has_edge(a,b) for a,b in combinations(s,2))
            rows.append((m,s,W is None or sum(W[v] for v in s)==Z))
    return W,rows

@cache
def local(dt,restricted):
    d,t = dt
    bd = patch(d)[1]
    p = tuple(bd.index(v) for v in t)
    conv = [sum((m>>b&1)<<i for i,b in enumerate(p)) for m in range(16)]
    return [(conv[m],S) for m,S,tight in localdata(d)[1] if tight or not restricted]

def graph(pair,k):
    blocks = pair*k
    off = np.cumsum([0]+[len(patch(d)[0]) for d,t in blocks]).tolist()
    G = nx.Graph()
    G.add_nodes_from(range(off[-1]))
    for j,(d,t) in enumerate(blocks):
        G.add_edges_from((off[j]+a,off[j]+b) for a,b in patch(d)[0].edges)
        h = (j+1)%len(blocks)
        for i in range(2):
            G.add_edge(off[j]+t[2+i],off[h]+blocks[h][1][i])
    assert nx.is_connected(G) and nx.number_of_selfloops(G)==0
    assert all(v==3 for _,v in G.degree) and not any(nx.triangles(G).values())
    assert nx.check_planarity(G)[0]
    return G

def sparse(entries,shape):
    if not entries: return csc_matrix(shape,dtype=np.int64)
    r,c,v = zip(*entries)
    return coo_matrix((np.array(v,dtype=np.int64),(r,c)),shape=shape).tocsc()

def flow_system(pair,k,restricted):
    # A nonnegative production flow is a distribution on derivation
    # trees: condition at each node on its type and its two end states.
    # This represents the convex hull of closed terminal-mask walks
    # exactly, not merely a stationary flow on the interface states.
    rows = [local(dt,restricted) for dt in pair]
    masks = [sorted({m for m,S in block}) for block in rows]
    sizes = [len(patch(d)[0]) for d,t in pair]
    children = {1:(-1,-2)}
    def split(h):
        if h not in children:
            a = h//2
            split(a); split(h-a)
            children[h] = (a,h-a)
    split(k)
    @cache
    def productions(h,p,r):
        if h<0:
            return tuple(m for m in masks[-h-1] if m>>2==r and not(p&m&3))
        a,b = children[h]
        return tuple(j for j in range(4) if productions(a,p,j) and productions(b,j,r))
    indices = {('total',):0}
    ee,uu = [],[]
    ncol = 0
    def column(items,vs=()):
        nonlocal ncol
        for key,val in items:
            if key not in indices: indices[key] = len(indices)
            ee.append((indices[key],ncol,val))
        uu.extend((v,ncol,-1) for v in vs)
        ncol += 1
    visited = set()
    leaves = set()
    def expand(h,p,r):
        key = (h,p,r)
        if key in visited: return
        visited.add(key)
        for j in productions(h,p,r):
            if h<0:
                mk = ('mask',-h-1,j)
                leaves.add(mk)
                column([(key,1),(mk,-1)])
            else:
                a,b = children[h]
                column([(key,1),((a,p,j),-1),((b,j,r),-1)])
                expand(a,p,j); expand(b,j,r)
    for p in range(4):
        if productions(k,p,p):
            column([(('total',),1),((k,p,p),-1)])
            expand(k,p,p)
    for j,block in enumerate(rows):
        offset = 0 if j==0 else sizes[0]
        for m,S in block:
            key = ('mask',j,m)
            if key in leaves:
                column([(key,1)],(offset+v for v in S))
    E = sparse(ee,(len(indices),ncol))
    U = sparse(uu,(sum(sizes),ncol))
    e = np.zeros(len(indices),np.int64)
    e[0] = 28
    return E,e,U

def certify(E,e,U,q,k,x):
    ix = np.flatnonzero(x>1e-11)
    D = vstack([E[:,ix],U[:,ix]*q.denominator]).toarray().astype(np.int64)
    b = np.r_[e,np.full(U.shape[0],-28*k*q.numerator,dtype=np.int64)]
    R = len(e)
    def verified(y):
        if not y or min(y)<0: return False
        den = lcm(*(a.denominator for a in y))
        z = D.astype(object) @ np.array([int(a*den) for a in y],dtype=object)
        return all(z[i]==int(b[i])*den for i in range(R)) and all(
            z[i]<=int(b[i])*den for i in range(R,len(b)))
    for bound in (10000,10**6,10**8):
        if verified([F(float(a)).limit_denominator(bound) for a in x[ix]]):
            return True
    active = np.r_[np.arange(R),R+np.flatnonzero(np.abs(D[R:]@x[ix]-b[R:])<1e-6)]
    if len(active)<len(ix): return False
    piv = qr(D[active].T.astype(float),pivoting=True,mode='economic')[2][:len(ix)]
    sel = active[piv]
    A = sp.Matrix(D[sel].tolist()).to_DM()
    bb = sp.Matrix([int(b[i]) for i in sel]).to_DM().convert_to(A.domain)
    if not A.det(): return False
    num,den = A.solve_den(bb)
    return verified([F(int(v),int(den)) for v in num.to_Matrix()])

def weighted(pair,k,W):
    tables = []
    off = 0
    for dt in pair:
        T = {}
        for m,S in local(dt,False):
            z = sum(W[off+v] for v in S)
            for p in range(4):
                if not(p&m&3):
                    key = (p,m>>2)
                    T[key] = max(z,T.get(key,-1))
        off += len(patch(dt[0])[0])
        tables.append(T)
    dp = {(a,a):0 for a in range(4)}
    for T in tables*k:
        nxt = {}
        for (start,p),val in dp.items():
            for r in range(4):
                if (p,r) in T:
                    key = (start,r)
                    nxt[key] = max(nxt.get(key,-1),val+T[p,r])
        dp = nxt
    return max(v for (s,r),v in dp.items() if s==r)

def solve(pair,k):
    q = F(11,28)
    E,e,U = flow_system(pair,k,True)
    n,N = U.shape
    lp = linprog(np.zeros(N),A_eq=E,b_eq=e,A_ub=U,b_ub=np.full(n,-11*k),
                 method='highs-ds')
    if lp.success and certify(E,e,U,q,k,lp.x):
        return q,None
    assert lp.success or lp.status==2,lp.message
    E,e,U = flow_system(pair,k,False)
    n,N = U.shape
    lp = linprog(np.r_[np.zeros(N),-1],
                 A_eq=hstack([E,csc_matrix((len(e),1))]),b_eq=e,
                 A_ub=hstack([U,csc_matrix(np.full((n,1),k))]),b_ub=np.zeros(n),
                 method='highs-ds')
    assert lp.success,lp.message
    W = integerize(-lp.ineqlin.marginals)
    z = weighted(pair,k,W)
    q = F(z,k*sum(W))
    assert abs(float(q)-lp.x[-1]/28)<1e-8
    assert certify(E,e,U,q,k,lp.x[:-1]), (pair,k,q,"uncertified primal")
    return q,W

def independent_check(G,W):
    adj = [sum(1<<j for j in G[i]) for i in range(len(G))]
    @cache
    def mw(S):
        if not S: return 0
        C=P=S&-S
        while P:
            b=P&-P; P-=b
            more=adj[b.bit_length()-1]&S&~C
            C|=more; P|=more
        if C!=S: return mw(C)+mw(S^C)
        i=max((j for j in range(len(G)) if S>>j&1),key=lambda j:(adj[j]&S).bit_count())
        R=S^(1<<i)
        return max(mw(R),W[i]+mw(R&~adj[i]))
    return mw(sum(1<<i for i,w in enumerate(W) if w))

t0 = monotonic()
hist = Counter()
work = sorted(groups, key=lambda pair:(not all(d[0]==22 for d,t in pair),pair))
for idx,pair in enumerate(work):
    if monotonic()-t0>250:
        print("budget stop at group",idx,"of",len(work),flush=True)
        break
    vals = []
    for k in (3,5,7):
        G = graph(pair,k)
        q,W = solve(pair,k)
        hist[k,str(q)] += groups[pair]
        vals.append(str(q))
        if q<F(3,8):
            full = W*k
            z = independent_check(G,full)
            assert F(z,sum(full))==q and 8*z<3*sum(full)
            print("COUNTEREXAMPLE:",sorted(G.edges()),full,z,flush=True)
            raise SystemExit
        if q<F(11,28):
            print("closure loss",pair,k,q,"motif weights",W,flush=True)
    if idx%8==0 or len(set(vals))>1:
        print("group",idx,"multiplicity",groups[pair],"values",vals,flush=True)
print("exact per-k histogram in this run:",sorted(hist.items()),flush=True)
```
