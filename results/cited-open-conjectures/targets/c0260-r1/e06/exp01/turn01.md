```python
from collections import Counter
from itertools import combinations
from math import comb
from shutil import which
from importlib.util import find_spec
import subprocess
import networkx as nx
from pysat.solvers import Solver

geng = which("nauty-geng") or which("geng")
print("Generators:", {s: which(s) for s in ("nauty-geng", "geng", "genreg", "snarkhunter")})
print("Canonical-label libraries:", {s: bool(find_spec(s)) for s in ("igraph", "pynauty")})

def edge(u, v):
    return (u, v) if u < v else (v, u)

def optimum(P):
    roots = [v for v, d in P.degree() if d == 2]
    assert len(roots) == 1 and nx.is_connected(P)
    x, = roots
    assert all(d == 3 for v, d in P.degree() if v != x)
    E = sorted(edge(u, v) for u, v in P.edges())
    N = set(P[x])
    B = [i for i, (u, v) in enumerate(E) if u in N or v in N]
    t = lambda i, c: 6*i+c+1
    F = []
    for i in range(len(E)):
        F.append([t(i,c) for c in range(6)])
        F.extend([-t(i,c), -t(i,d)] for c,d in combinations(range(6),2))
    for j,(a,b) in enumerate(E):
        for i in range(j):
            u,v = E[i]
            if u in (a,b) or v in (a,b):
                colors = range(6)
            elif any(P.has_edge(s,r) for s in (u,v) for r in (a,b)):
                colors = range(2,6)
            else:
                continue
            F.extend([-t(i,c), -t(j,c)] for c in colors)
    # b >= 1: a cubic neighbor of x cannot use just two ordinary colors.
    with Solver(name="g4", bootstrap_with=F) as S:
        for k in range(1,5):
            assumptions = [-t(i,c) for i in B for c in range(2+k,6)]
            if S.solve(assumptions=assumptions):
                model = set(S.get_model())
                w = [next(c for c in range(6) if t(i,c) in model) for i in range(len(E))]
                break
        else:
            raise AssertionError(("unrestricted lobe UNSAT", E))
    # Independently validate the witness using shortest paths in the actual line graph.
    L = nx.line_graph(P)
    W = {e:w[E.index(edge(*e))] for e in L}
    for e in L:
        for f,d in nx.single_source_shortest_path_length(L,e,cutoff=2).items():
            assert not (d and W[e] == W[f] and d <= 1+(W[e]>=2))
    assert len({w[i] for i in B if w[i]>=2}) == k
    return k, x, "".join(map(str,w))

def subdiv(H,u,v):
    P = H.copy()
    x = len(P)
    P.remove_edge(u,v)
    P.add_edges_from([(x,u),(x,v)])
    return P

def expand(P, kind):
    Q = P.copy()
    x, = [v for v,d in Q.degree() if d==2]
    a = len(Q)
    if kind == "triangle":
        u,v = sorted(Q[x])
        Q.remove_edges_from([(x,u),(x,v)])
        Q.add_edges_from([(u,a),(a,x),(x,a+1),(a+1,v),(a,a+1)])
    else:
        Q.add_edge(x,a)
        Q.add_edges_from((i,j) for i,j in combinations(range(a,a+4),2) if (i,j)!=(a,a+3))
    return Q

def test(label, graphs):
    hist, reps = Counter(), {}
    for P in graphs:
        k,x,w = optimum(P)
        hist[k] += 1
        if k not in reps:
            reps[k] = (len(P), x, sorted(edge(*e) for e in P.edges()), w)
        if k == 4:
            print("FORCED ORDINARY: p,root,edges,unrestricted witness", reps[k], flush=True)
            raise SystemExit
    if hist:
        print(label, "counts by exact b =", sorted(hist.items()), flush=True)
        return max(hist), reps[max(hist)]

atlas = nx.graph_atlas_g()
best = []
for p in range(5,14,2):
    if geng:
        m = (3*p-1)//2
        data = subprocess.check_output([geng,"-q","-c","-d2","-D3",str(p),f"{m}:{m}"])
        graphs = (nx.from_graph6_bytes(s) for s in data.splitlines())
    elif p <= 7:
        graphs = (G for G in atlas if len(G)==p and
                  sorted(dict(G.degree()).values())==[2]+[3]*(p-1) and nx.is_connected(G))
    else:
        continue
    best.append(test(f"exhaustive p={p}",graphs))

def samples(p, count=96):
    for j in range(count):
        kind = j%3
        base = p-(0,2,4)[kind]
        if base < 5:
            continue
        seed = 100000*p+j
        while True:
            H = nx.random_regular_graph(3,base-1,seed=seed)
            if nx.is_connected(H):
                break
            seed += 10000000
        E = sorted(edge(*e) for e in H.edges())
        P = subdiv(H,*E[(17*j+11)%len(E)])
        yield P if not kind else expand(P,("triangle","diamond")[kind-1])

for p in range(9,24,2):
    best.append(test(f"seeded sample p={p} (multiplicity retained)",samples(p)))
print("First maximum-b witness (p, root, lex edges, colors):",max(best,key=lambda z:z[0]))
```
