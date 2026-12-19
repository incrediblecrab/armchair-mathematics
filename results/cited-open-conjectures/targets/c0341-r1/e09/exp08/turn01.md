```python
from itertools import product, combinations
from collections import Counter
from fractions import Fraction
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

# Ports 0,...,9 in rim order; poles 10,11; common neighbors 12,...,21.
free = (1, 2, 4, 5, 6, 8, 9)
base = (1, 1, 1, 2, 1, 1, 1, 2, 1, 1)
G = nx.Graph()
triples = []
for i in range(10):
    G.add_edge(i, (i+1) % 10, length=base[i], rim=i)
    t = (i, (i+2) % 10, 10+i%2)
    triples.append(t)
    for v in t:
        G.add_edge(12+i, v, length=1, rim=-1)
    G.add_edge(12+i, 12+(i+2) % 10, length=7, rim=-1)
assert nx.check_planarity(G)[0]

# Parities never change. Every cycle that can disqualify a vector is
# already odd and at most 7 long at the componentwise lower bound.
cuts = set()
def dfs(start, path, length, used):
    for v, e in G[path[-1]].items():
        n = length + e["length"]
        if n > 7:
            continue
        r = e["rim"]
        edges = used + ((free.index(r),) if r in free else ())
        if v == start:
            if len(path) >= 3 and path[1] < path[-1] and n % 2:
                cuts.add((tuple(sorted(edges)), 9-n))
        elif v > start and v not in path:
            dfs(start, path+(v,), n, edges)
for s in G:
    dfs(s, (s,), 0, ())

eligible = {x for x in product((1,3,5,7), repeat=7)
            if all(sum(x[j]-1 for j in js) >= d for js,d in cuts)}
minimal = sorted(x for x in eligible
                 if not any(x[:i]+(x[i]-2,)+x[i+1:] in eligible
                            for i in range(7) if x[i] > 1))
print("free indices:", free, "tested:", 4**7, "eligible:", len(eligible),
      "minimal:", len(minimal), "short-cycle cuts:", len(cuts), flush=True)

sets = [m for m in range(128) if m.bit_count() == 3]
adj = np.array([[int(not (p&q)) for q in sets] for p in sets], dtype=np.int64)
walk = {l: np.linalg.matrix_power(adj,l)>0 for l in (1,2,3,5,7)}
for l,R in walk.items():
    for i,p in enumerate(sets):
        for j,q in enumerate(sets):
            t = (p&q).bit_count()
            assert R[i,j] == (t <= l//2 if l%2 else 3-t <= l//2)

bits = ((np.arange(4096)[None,:] >> np.arange(12)[:,None]) & 1)
E = np.vstack([np.ones(4096,dtype=int), bits])
h = [7]+[3]*12
stats = Counter()
for x in minimal:
    lengths = list(base)
    for i,v in zip(free,x):
        lengths[i] = v
    U = [np.max(bits[list(t)],axis=0) for t in triples]
    rhs = [4]*10
    for i,l in enumerate(lengths):
        both = bits[i] * bits[(i+1)%10]
        U.append(both if l%2 else -both)
        rhs.append(l//2 if l%2 else l//2-3)
    U = np.array(U)
    lp = linprog(np.zeros(4096), A_eq=E, b_eq=h, A_ub=U, b_ub=rhs,
                 bounds=(0,None), method="highs-ds")
    exact = False
    if lp.success:
        support = np.flatnonzero(lp.x > 1e-10)
        mass = [Fraction(float(lp.x[j])).limit_denominator(10**6) for j in support]
        D = lcm(*(v.denominator for v in mass))
        nums = np.array([int(v*D) for v in mass], dtype=object)
        exact = (all(nums >= 0) and
                 all(E[:,support] @ nums == np.array(h,dtype=object)*D) and
                 all(U[:,support] @ nums <= np.array(rhs,dtype=object)*D))
        if exact:
            stats["rational verified"] += 1
            print("LP witness",x,"scale",D,"nonzero atoms",len(nums),flush=True)
    if not exact:
        print("LP unresolved",x,lp.message,flush=True)

    # Look for a smaller, integral witness to the same reduced LP.
    def z(v,c):
        return 7*v+c+1
    with Solver(name="g4") as sat:
        def vertex(v):
            for S in combinations(range(7),5):
                sat.add_clause([z(v,c) for c in S])
            for S in combinations(range(7),4):
                sat.add_clause([-z(v,c) for c in S])
        def edge(v,w):
            for c in range(7):
                sat.add_clause([-z(v,c),-z(w,c)])
        for v in range(22):
            vertex(v)
        for i,t in enumerate(triples):
            for v in t:
                edge(12+i,v)
        for i,l in enumerate(lengths):
            j = (i+1)%10
            if l == 2:
                v = 22+i
                vertex(v)
                edge(i,v)
                edge(j,v)
            elif l < 7:
                for S in combinations(range(7),(l+1)//2):
                    sat.add_clause([-z(v,c) for v in (i,j) for c in S])
        for c in range(7):
            sat.add_clause([z(0,c) if c<3 else -z(0,c)])
            sat.add_clause([z(1,c) if 3<=c<6 else -z(1,c)])
        sat.conf_budget(30000)
        ans = sat.solve_limited()
        if ans:
            model = set(sat.get_model())
            p = [sum(1<<c for c in range(7) if z(v,c) in model) for v in range(22)]
            assert all(m in sets for m in p)
            assert all(not (p[12+i]&p[v]) for i,t in enumerate(triples) for v in t)
            assert all(walk[l][sets.index(p[i]),sets.index(p[(i+1)%10])]
                       for i,l in enumerate(lengths))
            assert all(walk[7][sets.index(p[12+i]),sets.index(p[12+(i+2)%10])]
                       for i in range(10))
            stats["integral verified"] += 1
            print("7:3 witness",x,"terminal masks",p[:12],"neighbor masks",p[12:],flush=True)
        else:
            print("integral solver",x,ans,flush=True)
print("minimal-vector results:",dict(stats))
```
