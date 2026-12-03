```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import time
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter, defaultdict
from math import factorial, prod
import numpy as np
import networkx as nx
import sympy as sp
from pysat.solvers import Solver

# Enumerate inclusion-maximal feasible edge masks, not every subgraph.
# Both partition obstructions are upward closed, so every survivor has
# a feasible saturated envelope. No spectral edge monotonicity is used.
def census(q,deadline):
    t = q+4
    E = list(combinations(range(q),2))
    K = 1<<q
    allS = (1<<K)-1
    order = sorted(range(1,K),key=int.bit_count)
    sub = [[s for s in order if s&S==s] for S in range(K)]
    up = [sum(1<<s for s in range(K) if s&S==S) for S in range(K)]
    downblue = [sum(1<<s for s in range(K) if not s&S) for S in range(K)]
    edge = [sum(1<<j for j,(a,b) in enumerate(E) if S>>a & S>>b & 1)
            for S in range(K)]
    var = {1<<a|1<<b:j+1 for j,(a,b) in enumerate(E)}
    defs = []
    for S in order:
        if 3<=S.bit_count()<=5:
            v = var[S] = len(var)+1
            es = [j+1 for j in range(len(E)) if edge[S]>>j&1]
            defs.extend([[-v,e] for e in es])
            defs.append([v]+[-e for e in es])
    perms = [[sum(1<<p[i] for i in range(4) if j>>i&1) for j in range(15)]
             for p in permutations(range(4))]
    seen,graphs,masks = set(),defaultdict(list),[]
    stats = Counter()
    labelled = 0

    def addgraph(m,h):
        g = nx.Graph()
        g.add_nodes_from(range(t))
        g.add_edges_from(combinations(range(4),2))
        g.add_edges_from((i,j+4) for j in range(q) for i in range(4) if m[j]>>i&1)
        g.add_edges_from((a+4,b+4) for j,(a,b) in enumerate(E) if h>>j&1)
        deg = list(dict(g.degree()).values())
        key = tuple(sorted((deg[i],tuple(sorted(deg[j] for j in g[i]))) for i in g))
        if not any(nx.is_isomorphic(g,g0) for g0 in graphs[key]):
            graphs[key].append(g)
            masks.append(sum(1<<k for k,(i,j) in enumerate(combinations(range(t),2))
                             if g.has_edge(i,j)))

    for m in combinations_with_replacement(range(15),q):
        if m in seen:
            continue
        if time.monotonic()>deadline:
            print("PARTIAL census",t,"boundary orbits",stats["boundary"],
                  "distinct saturated classes found",len(masks),dict(stats),flush=True)
            return
        orb = {tuple(sorted(p[j] for j in m)) for p in perms}
        seen.update(orb)
        stats["boundary"] += 1
        U = [15]*K
        imposs = 0
        forb = []
        clauses = []
        for S in order:
            b = S&-S
            U[S] = U[S^b]&m[b.bit_length()-1]
            if imposs>>S&1:
                continue
            if S.bit_count()+U[S].bit_count()>=5:
                imposs |= up[S]
                clauses.append([-var[S]])
                forb.append(edge[S])
        eligible = [S for S in order if not imposs>>S&1 and S.bit_count()<=4]
        sees = [sum(1<<i for i in range(q) if m[i]>>a&1) for a in range(4)]
        # A missing anchor incidence must create a K5 if added. For the
        # outsider subset S of that K5, all other outsiders must see a,
        # and S must have at least 4-|S| common old anchor neighbors.
        ok = True
        for i,bits in enumerate(m):
            if bits.bit_count()==3:
                continue
            for a in range(4):
                if bits>>a&1:
                    continue
                choices = [S for S in eligible if S>>i&1 and not S&~(sees[a]|1<<i)
                           and S.bit_count()+U[S].bit_count()>=4]
                if not choices:
                    ok = False
                    break
                assert all(S in var for S in choices)
                clauses.append([var[S] for S in choices])
            if not ok:
                break
        if not ok:
            continue

        colors = []
        for r in (1,2,4,8,3,5,9):
            def req(c):
                k = c.bit_count()
                return [S for S in eligible if S.bit_count()<=k+1
                        and S.bit_count()+(U[S]&c).bit_count()>k]
            red,blue = req(r),req(15^r)
            live = allS
            for S in red:
                if S.bit_count()==1:
                    live &= ~up[S]
            for S in blue:
                if S.bit_count()==1:
                    live &= ~downblue[S]
            if live:
                colors.append((live,[(S,up[S]) for S in red if S in var],
                                    [(S,downblue[S]) for S in blue if S in var]))

        scale = len(orb)*factorial(q)//prod(factorial(z) for z in Counter(m).values())
        byedge = [[f for f in forb if f>>j&1] for j in range(len(E))]
        with Solver(name="g3",bootstrap_with=defs+clauses) as sat:
            sat.set_phases(list(range(1,len(E)+1)))
            while sat.solve():
                stats["master incumbents"] += 1
                model = sat.get_model()
                h = sum(1<<j for j in range(len(E)) if model[j]>0)
                for j,fs in enumerate(byedge):
                    if h>>j&1:
                        continue
                    u = h|1<<j
                    if not any(u&f==f for f in fs):
                        h = u
                cut = False
                for live,red,blue in colors:
                    for L in (red,blue):
                        for S,z in L:
                            if h&edge[S]==edge[S]:
                                live &= ~z
                                if not live:
                                    break
                        if not live:
                            break
                    if live:
                        # Retain this coloring's disjunction for every
                        # subsequent edge mask at the same fixed boundary.
                        s = (live&-live).bit_length()-1
                        clause = [var[S] for S,_ in red if S&s==S]
                        clause += [var[S] for S,_ in blue if not S&s]
                        sat.add_clause(clause)
                        stats["separated coloring cuts"] += 1
                        cut = True
                if cut:
                    continue
                addgraph(m,h)
                labelled += scale
                stats["surviving canonical-boundary masks"] += 1
                sat.add_clause([j+1 for j in range(len(E)) if not h>>j&1])

    # Independently audit all class representatives and the labeled total.
    labelled2 = 0
    twinfree = []
    uniform = []
    for gs in graphs.values():
        for g in gs:
            A = nx.to_numpy_array(g,dtype=np.int64)
            adj = A@(1<<np.arange(t,dtype=np.int64))
            d = np.zeros(1<<t,dtype=np.int8)
            for j in range(t):
                k = 1<<j
                d[k:2*k] = np.maximum(d[:k],1+d[np.arange(k)&int(adj[j])])
            assert d[-1]==4 and not any(np.any((d<=k)&(d[::-1]<=4-k)) for k in (1,2))
            assert all(d[int(adj[i]&adj[j])]>=3 for i,j in combinations(range(t),2)
                       if not A[i,j])
            k4 = sum(d[s]==4 for s in range(1<<t) if s.bit_count()==4)
            aut = sum(1 for _ in nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
            labelled2 += int(k4)*factorial(q)*24//aut
            m = sum(int(A[i,j])<<k for k,(i,j) in enumerate(combinations(range(t),2)))
            if len(np.unique(A,axis=0))==t:
                twinfree.append(hex(m))
            P = sp.Matrix(A.tolist()).charpoly().as_poly()
            roots = P.intervals(eps=sp.Rational(1,10**13))
            assert sum(k for _,k in roots)==t
            pos = [(a,b,k) for (a,b),k in roots if b>0]
            assert all(a>=0 for a,b,k in pos)
            lo = sum(k*a*a for a,b,k in pos)/t**2
            hi = sum(k*b*b for a,b,k in pos)/t**2
            uniform.append((lo,hi,m))
    assert labelled==labelled2
    best = max(uniform,key=lambda x:x[0])
    print("order",t,"saturated feasible classes",len(masks),"twin-free",len(twinfree),
          "fixed-K4 labelled saturated masks",labelled,"stats",dict(stats),
          "uniform saturated maximum s+/n², endpoints / 1e9",
          int(sp.floor(10**9*best[0])),int(sp.ceiling(10**9*max(x[1] for x in uniform))),
          "best mask",hex(best[2]),"twin-free envelope masks",twinfree,flush=True)

deadline = time.monotonic()+253
for q in (5,6,7):
    census(q,deadline)
```
