```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import lcm

import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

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
        ok,E = nx.check_planarity(G)
        assert ok
        aut = list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
        def after(v,u):
            ns = list(E.neighbors_cw_order(v))
            i = ns.index(u)
            return ns[i+1:]+ns[:i]
        for u,v in sorted(tuple(sorted(e)) for e in G.edges):
            if (u,v)!=min(tuple(sorted((f[u],f[v]))) for f in aut):
                continue
            bd = tuple(after(u,v)+after(v,u))
            V = sorted(set(G)-{u,v})
            H = nx.relabel_nodes(G.subgraph(V),dict(zip(V,range(len(V)))),copy=True)
            bd = tuple(V.index(x) for x in bd)
            autos = list(nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
            layouts = set()
            for s in (bd,bd[::-1]):
                for i in range(4):
                    a,b,c,d = s[i:]+s[:i]
                    layouts.add(min(tuple(f[x] for x in (a,b,d,c)) for f in autos))
            yield (pid,u,v),H,bd,sorted(layouts)

def local_upper(H):
    sets = list(nx.find_cliques(nx.complement(H)))
    M = np.zeros((len(sets),len(H)),dtype=np.int8)
    for i,S in enumerate(sets):
        M[i,S]=1
    lp = linprog(-np.ones(len(H)),A_ub=M,b_ub=np.ones(len(sets)),method="highs-ds")
    assert lp.success
    W = [F(float(x)).limit_denominator(10**6) for x in lp.x]
    assert min(W)>=0 and sum(W)>0
    return max(sum(W[v] for v in S) for S in sets)/sum(W)

P = list(combinations(range(5),2))
N = len(P)
perms = [tuple(P.index(tuple(sorted((p[i],p[j])))) for i,j in P)
         for p in permutations(range(5))]
orbits = {}
for t in product(range(N),repeat=4):
    if t not in orbits:
        for f in perms:
            orbits[tuple(f[x] for x in t)] = t
representatives = sorted(set(orbits.values()))
disjoint = [[not (set(a)&set(b)) for b in P] for a in P]
compatible = [tuple(i*N+j for i in range(N) for j in range(N)
                    if disjoint[i][a] and disjoint[j][b])
              for a,b in product(range(N),repeat=2)]
start = [next(i*N+j for i,j in product(range(N),repeat=2)
              if len(set(P[i])&set(P[j]))==h) for h in range(3)]

def profiles(H,bd):
    var = lambda v,c: 1+5*v+c
    good = set()
    with Solver(name='g4') as sat:
        for v in H:
            for D in combinations(range(5),4):
                sat.add_clause([var(v,c) for c in D])
            for D in combinations(range(5),3):
                sat.add_clause([-var(v,c) for c in D])
        for a,b in H.edges:
            for c in range(5):
                sat.add_clause([-var(a,c),-var(b,c)])
        if not sat.solve():
            return []
        for t in representatives:
            fixed = [var(v,c) for v,i in zip(bd,t) for c in P[i]]
            if sat.solve(assumptions=fixed):
                true = {x for x in sat.get_model() if x>0}
                sets = [frozenset(c for c in range(5) if var(v,c) in true)
                        for v in range(len(H))]
                assert all(len(s)==2 for s in sets)
                assert all(sets[a].isdisjoint(sets[b]) for a,b in H.edges)
                assert all(sets[v]==frozenset(P[i]) for v,i in zip(bd,t))
                good.add(t)
    return [t for t,r in orbits.items() if r in good]

def relation(good,bd,t):
    # State: the two 2-subsets on the preceding right ports.
    order = [bd.index(x) for x in t]
    left = [0]*(N*N)
    for s in good:
        a,b,c,d = (s[i] for i in order)
        left[a*N+b] |= 1<<(c*N+d)
    out = [0]*(N*N)
    for i,m in enumerate(left):
        for j in compatible[i]:
            out[j] |= m
    return tuple(out)

def advance(bits,T):
    out = 0
    while bits:
        b = bits & -bits
        out |= T[b.bit_length()-1]
        bits -= b
    return out

Ts = []
@cache
def cyclic(ids,k):
    # It suffices to start at one pair of each intersection size by S5 symmetry.
    for i in start:
        S = 1<<i
        for h in ids*k:
            S = advance(S,Ts[h])
            if not S:
                break
        if S & (1<<i):
            return True
    return False

types = Counter()
layoutcount = Counter()
type_index = {}
hardpatch = []
for desc,H,bd,ls in patches():
    ub = local_upper(H)
    good = profiles(H,bd) if ub>=F(2,5) else []
    if not good or ub==F(3,7):
        hardpatch.append((desc,str(ub),len(ls),bool(good)))
    if good:
        # Some canonical automorphisms can send a boundary vertex to
        # another port, never a nonport (the ports are exactly degree two).
        assert set(bd)=={x for x,d in H.degree if d==2}
    for t in ls:
        T = relation(good,bd,t)
        if T not in type_index:
            type_index[T] = len(Ts)
            Ts.append(T)
        h = type_index[T]
        types[h,ub]+=1
        layoutcount[ub]+=1

print("number of layouts by patch upper bound:",sorted((str(q),n) for q,n in layoutcount.items()))
print("number of 5:2 transition relations:",len(Ts))
print("non-5:2 patches and 3/7 patches:",hardpatch)
print("transition types (id, patch upper bound, layouts):",
      sorted((h,str(q),m) for (h,q),m in types.items()))

# All these straight-track assemblies embed on an annulus: each patch is
# in a disk with clockwise boundary (L0,L1,R1,R0), and no joins cross.
# Count unordered pairs of oriented layouts, including repetition.
for k in (3,5,7):
    ah,bh = Counter(),Counter()
    for (h,q),m in types.items():
        ah[str(q),cyclic((h,),k)] += m
    groups = sorted(types.items())
    for i,((h,q),m) in enumerate(groups):
        for j in range(i,len(groups)):
            (f,r),n = groups[j]
            num = m*n if i!=j else m*(m+1)//2
            bh[str(min(q,r)),cyclic((h,f),k)] += num
    assert sum(ah.values())==787 and sum(bh.values())==787*788//2
    print("k",k,"(patch upper, closed 5:2 feasible): A^k",sorted(ah.items()),
          "(AB)^k",sorted(bh.items()),flush=True)
```
