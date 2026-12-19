```python
import networkx as nx
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import isqrt, lcm

def weights(G):
    return Counter(G.degree(u) * G.degree(v) for u, v in G.edges())

def minus(a, b):
    c = a.copy()
    c.subtract(b)
    return c

@lru_cache(None)
def basis(p):
    # 1/sqrt(p) = sqrt(q)/(a*q), with q squarefree.
    q, a = p, 1
    for i in range(2, isqrt(p) + 1):
        while q % (i*i) == 0:
            q //= i*i
            a *= i
    return q, a*q

def normal(c):
    out = defaultdict(Fraction)
    for p, k in c.items():
        if k:
            q, den = basis(p)
            out[q] += Fraction(k, den)
    return {q: k for q, k in out.items() if k}

def sign(c):
    v = normal(c)
    if not v:
        return 0
    den = lcm(*(k.denominator for k in v.values()))
    s = 256
    while True:
        lo = hi = 0
        for q, k in v.items():
            b = int(k * den)
            t = isqrt(q*s*s)
            u = t + (t*t != q*s*s)
            lo += min(b*t, b*u)
            hi += max(b*t, b*u)
        if lo > 0 or hi < 0:
            return 1 if lo > 0 else -1
        s *= s

def metric(G):
    D = dict(nx.all_pairs_shortest_path_length(G))
    E = {v: max(d.values()) for v, d in D.items()}
    return D, E, min(E.values())

def with_leaves(G, x, ell):
    A = G.copy()
    A.add_edges_from((x, -j-1) for j in range(ell))
    return A

stats, by_tag, attained = Counter(), Counter(), {}
minima = {}
for G in nx.graph_atlas_g():
    n, m = len(G), G.number_of_edges()
    if n < 3 or m < n or not nx.is_connected(G):
        continue
    stats["connected cyclic graphs"] += 1
    V = set(G)
    blocks = [set(b) for b in nx.biconnected_components(G) if len(b) >= 3]
    D, E, r = metric(G)
    W = weights(G)
    gap = sign(minus(W, Counter({1: r})))
    stats[f"sign(R-rad)={gap}"] += 1
    if gap < 0:
        print("PAPER COUNTEREXAMPLE:", sorted(G.edges()), W, E)
    shaped = len(blocks) == 1
    if shaped:
        B = blocks[0]
        shaped = (all(len(set(G[v])-B) <= 1 for v in B)
                  and all(G.degree(v) <= 2 for v in V-B))
    found = False
    separated = set()
    for x in nx.articulation_points(G):
        C = sorted(nx.connected_components(G.subgraph(V-{x})), key=min)
        A = [G.subgraph(c|{x}) for c in C]
        h = [max(D[x][v] for v in c) for c in C]
        cyc = [i for i, a in enumerate(A) if a.number_of_edges() >= len(a)]
        path = [nx.is_tree(a) and a.degree(x)==1 and max(dict(a.degree()).values()) <= 2
                for a in A]
        assert all(path[i] == (len(c)==h[i]) for i,c in enumerate(C))
        loc = [next(i for i,c in enumerate(C) if b-{x} <= c) for b in blocks]
        choices = defaultdict(set)
        for i,j in combinations(range(len(blocks)), 2):
            a,b = loc[i],loc[j]
            if a != b:
                separated.add((i,j))
                assert a in cyc and b in cyc
        for i in cyc:
            if any(j != i and h[j] >= h[i] for j in cyc):
                choices[(i,)].add("separated cycles")
        if len(C) >= 3:
            for d in range(len(C)):
                if h[d] != max(h):
                    continue
                if not path[d]:
                    choices[tuple(i for i in range(len(C)) if i!=d)].add("deep nonpath")
                else:
                    for i in cyc:
                        choices[(i,)].add("deep path")
        for inds, tags in choices.items():
            found = True
            S = set.union(*(C[i] for i in inds))
            T = V-S
            side = G.subgraph(S|{x})
            height = max(D[x][v] for v in S)
            H = max(D[x][v] for v in T)
            tip = min(v for v in S if D[x][v]==height)
            P = set(nx.shortest_path(G, x, tip))
            G1 = G.subgraph(T|P)
            assert H >= height and len(P)==height+1 and len(S)>height
            assert len(G1)<n and G1.number_of_edges()<m and nx.is_connected(G1)
            assert G1.number_of_edges()>=len(G1) or max(dict(G1.degree()).values())>=3
            if "separated cycles" in tags:
                assert G1.number_of_edges()>=len(G1)
            D1, E1, r1 = metric(G1)
            assert r1==r and E[x]==E1[x]==H
            for y in T:
                assert E[y]==E1[y]==max(max(D[y][v] for v in T), D[y][x]+height)
            for verts, dist, ecc in [(S,D,E), (P-{x},D1,E1)]:
                assert all(ecc[v]>=dist[v][x]+H>H for v in verts)

            k = side.degree(x)
            nbr = set(G[x]) & T
            ell = len(nbr)
            delta = minus(W, weights(G1))
            leaf_delta = minus(weights(with_leaves(side,x,ell)),
                               weights(with_leaves(G.subgraph(P),x,ell)))
            correction = Counter()
            for v in nbr:
                correction[(k+ell)*G.degree(v)] += 1
                correction[(1+ell)*G.degree(v)] -= 1
            correction[k+ell] -= ell
            correction[1+ell] += ell
            assert not normal(minus(minus(delta,leaf_delta),correction))
            assert sign(correction)>=0 and sign(leaf_delta)>=0 and sign(delta)>=0
            stats["distinct compressions"] += 1
            stats["height ties"] += (H==height)
            stats["strict retained-weight corrections"] += (sign(correction)>0)
            stats["tree outputs"] += nx.is_tree(G1)
            stats["zero R decreases"] += (sign(delta)==0)
            for tag in tags:
                by_tag[tag] += 1
                if tag not in minima or sign(minus(delta,minima[tag]))<0:
                    minima[tag] = delta
                    attained[tag] = (sorted(G.edges()), x, sorted(S), sorted(P),
                                     (n,m,r), (len(G1),G1.number_of_edges(),r1))
    assert len(separated)==len(blocks)*(len(blocks)-1)//2
    assert found == (not shaped), sorted(G.edges())
    stats["graphs outside proposed form"] += found

print(dict(stats))
print("Choices by rule (can overlap):", dict(by_tag))
for tag in sorted(minima):
    print(tag, "minimum R decrease {q: coefficient of sqrt(q)}:",
          {q:str(a) for q,a in sorted(normal(minima[tag]).items())},
          "witness (edges,x,compressed vertices,geodesic vertex set,before,after):",
          attained[tag])
```
