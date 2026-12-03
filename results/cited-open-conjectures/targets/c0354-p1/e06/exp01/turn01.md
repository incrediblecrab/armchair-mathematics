```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb
import networkx as nx

d = 5
masks = range(1 << d)
size = int.bit_count
pref = [[size(S & ((1 << j) - 1)) for j in range(d + 1)] for S in masks]
M = [[max(pref[S][j] + pref[T][j] - j for j in range(d + 1))
      for T in masks] for S in masks]

def compatible(u, v):
    a, S, b = u
    c, T, e = v
    return M[S][T] >= max(a + c, size(S) + size(T) + b + e - d)

# M <= |S| in a self-test, so 2a <= |S| and 2b <= d-|S|.
V = [(a, S, b) for S in masks for a in range(d + 1) for b in range(d + 1)
     if compatible((a, S, b), (a, S, b))]
assert all(a + b <= 2 for a, S, b in V)
G = nx.Graph()
G.add_nodes_from(V)
G.add_edges_from((u, v) for u, v in combinations(V, 2) if compatible(u, v))

ab = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
multiplicity = Counter()
representative = {}
for C in nx.find_cliques(G):
    counts = Counter((a, b) for a, S, b in C)
    h = tuple(counts[i] for i in ab)
    multiplicity[h] += 1
    representative.setdefault(h, tuple(sorted(C)))

print("vertices, edges, maximal cliques, distinct polynomials:",
      len(V), G.number_of_edges(), sum(multiplicity.values()), len(multiplicity))
print("type counts in basis order", ab, ":", [sum((a, b) == i for a, S, b in V) for i in ab])

def W(h, p, q):
    c, u, v, r, s, t = h
    return c + u*p + v*q + r*comb(p, 2) + s*p*q + t*comb(q, 2)

def K(m, t):
    r, free = divmod(m - t, 2)
    return (1 << free) * sum(comb(t + 2*r, j) for j in range(r + 1))

def best_split(p, q):
    n = p + q + d
    return max(K(m, p)*K(n-m, q) for m in range(p, n-q+1))

cones = [
    ("p <= q < 2p", lambda x, y: (1+x+y, 1+2*x+y),
     lambda p, q: 2*(p+3)*(q+3)),
    ("q >= 2p", lambda x, y: (1+x, 2+2*x+y),
     lambda p, q: 2*(1 + q+4 + comb(q+4, 2))),
]

def newton(f):
    z, X, Y = f(0, 0), f(1, 0), f(0, 1)
    return (z, X-z, Y-z, f(2, 0)-2*X+z, f(1, 1)-X-Y+z, f(0, 2)-2*Y+z)

def verify_win(h, p, q):
    C = [(a,S,b) for a,S,b in representative[h] if a <= p and b <= q]
    count = sum(comb(p,a)*comb(q,b) for a,S,b in C)
    pairs = list(combinations_with_replacement(C, 2))
    min_inter = min(max(0,p-a-c) + size(S & T) + max(0,b+e-q)
                    for (a,S,b),(c,T,e) in pairs)
    max_union = max(min(p,2*p-a-c) + size(S | T) + min(q,b+e)
                    for (a,S,b),(c,T,e) in pairs)
    n = p+q+d
    B = best_split(p,q)
    assert count == W(h,p,q) and count > B and min_inter >= p and max_union <= n-q
    print("WIN (n,p,q), size, best product, min intersection, max union:",
          (n,p,q), count, B, min_inter, max_union)
    print("full types (a,S-mask,b), low bit = first middle point:", C)

for name, coords, benchmark in cones:
    cert = {}
    for h in multiplicity:
        def gap(x, y):
            p, q = coords(x, y)
            return benchmark(p, q) - W(h, p, q)
        cert[h] = newton(gap)
    bad = [h for h,z in cert.items() if min(z) < 0]
    zero = [h for h,z in cert.items() if not any(z)]
    print(name, "gap coefficient minima [1,x,y,C(x,2),xy,C(y,2)]:",
          tuple(map(min, zip(*cert.values()))))
    print("uncertified:", len(bad), "identically tight profiles and multiplicities:",
          [(h, multiplicity[h]) for h in zero])
    for h in bad[:12]:
        print("unresolved profile, gap coefficients:", h, cert[h])
    if bad:
        for x in range(41):
            for y in range(41):
                p,q = coords(x,y)
                for h in bad:
                    if W(h,p,q) > benchmark(p,q):
                        verify_win(h,p,q)
                        raise SystemExit

for p,q in [(1,1),(1,2),(2,2),(2,3),(2,4),(5,9),(5,10),(20,21),(20,60)]:
    weights = {h: W(h,p,q) for h in multiplicity}
    opt = max(weights.values())
    B = best_split(p,q)
    assert B == cones[int(q >= 2*p)][2](p,q)
    print("(p,q), unrestricted count, best product, maximizing profiles:",
          (p,q), opt, B, sum(v == opt for v in weights.values()))
```
