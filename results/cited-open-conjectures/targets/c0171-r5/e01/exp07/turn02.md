```python
from collections import Counter
from itertools import product
from math import isqrt
import networkx as nx
import sympy as sp

# Exact certificates for a bound that does not require bounded parameters.
t, x, r = sp.symbols("t x r")
Q = sp.Rational
identities = [
    (t*(t-1) - (t-Q(3,5))**2, (5*t-9)/25),
    ((x-Q(3,5))**2 + 4 - Q(7,6)*(3*x-1),
     (x-Q(47,20))**2 + Q(1,240)),
    (Q(7,6)*(r-1)*r**2/(r**2-2) - r,
     r*(r-3)*(r-4)/(6*(r**2-2)))
]
assert all(sp.cancel(lhs-rhs) == 0 for lhs, rhs in identities)
print("Exact slack identities:", [rhs for _, rhs in identities])

def check(s, w, k):
    W = w*k
    M = len(W)
    # Construct the simple quotient directly from the original cycle power.
    owner = [i for i, size in enumerate(W) for _ in range(size)]
    n = len(owner)
    G = nx.Graph()
    G.add_nodes_from(range(M))
    for j, a in enumerate(owner):
        for step in range(1, s+1):
            b = owner[(j+step) % n]
            if a != b:
                G.add_edge(a, b)
    radius = nx.radius(G)
    scale = 10**20
    counts = Counter(G.degree[a]*G.degree[b] for a, b in G.edges)
    lower = sum(cnt*isqrt(scale**2//d) for d, cnt in counts.items())
    assert lower >= radius*scale

    F = []
    for i in range(M):
        j, cost = i+1, 1
        while cost + W[j % M] <= s:
            cost += W[j % M]
            j += 1
        F.append(j-i)
    assert sum(F) == len(G.edges)
    assert all(G.has_edge(i, (i+j) % M)
               for i in range(M) for j in range(1, F[i]+1))

    # A periodic greedy orbit partitions a q-fold cover into H consecutive cliques.
    seen, orbit, v = {}, [], 0
    while v % M not in seen:
        seen[v % M] = len(orbit)
        orbit.append(v)
        v += F[v % M]
    X = orbit[seen[v % M]:] + [v]
    sizes = [b-a for a, b in zip(X, X[1:])]
    H, q = len(sizes), sum(sizes)//M
    assert sum(sizes) == q*M and H >= 3
    for j, (a, b) in enumerate(zip(X, X[1:])):
        degree_bound = sizes[j-1]+sizes[j]+sizes[(j+1) % H]-1
        assert all(G.degree[z % M] <= degree_bound for z in range(a+1,b+1))
        assert all(G.has_edge(z % M, y % M)
                   for z in range(a,b) for y in range(z+1,b+1))
    steps = 2*(radius-1)
    lengths = [sum(sizes[(j+i) % H] for i in range(steps)) for j in range(H)]
    assert max(lengths) <= M-2 and sum(lengths) == steps*q*M

    if 1 in sizes:
        assert q == 1 and 2*radius <= H and 2*lower >= H*scale
        return "singleton gap", q
    assert 12*q*lower > 7*H*scale
    return "all gaps >= 2", q

stats = Counter()
maxwind = (0, None)
for s in range(1, 9):
    words = {(s,)*a+(1,)*b+(u,)*c
             for a,b,c in product(range(4), repeat=3) if a+b+c
             for u in range(1,s+1)}
    for w in sorted(words):
        k0 = max(10,2*s)//len(w)+1
        for k in (k0,k0+1):
            case, q = check(s,w,k)
            stats[case, q > 1] += 1
            if q > maxwind[0]:
                maxwind = q, (s,w,k)
print("Direct quotient/BFS checks by (case, multiple winding):", sorted(stats.items()))
print("Largest winding and its (s,w,k):", maxwind)
```
