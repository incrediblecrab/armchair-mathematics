```python
from collections import Counter
from functools import cache
from math import prod
import networkx as nx
import sympy as sp

n = 10
q = sp.symbols("q")
one = sp.Poly(1, q, domain=sp.ZZ)
factor = [one] + [sp.Poly(1 - q**j, q, domain=sp.ZZ) for j in range(1, n + 1)]
D = prod(factor[1:], start=one)
phi = sp.Poly(sp.cyclotomic_poly(14, q), q, domain=sp.ZZ)

@cache
def signed_remainder(parts):
    # Inclusion-exclusion: each component of size j contributes 1/(1-q^j).
    den = prod((factor[j] for j in parts), start=one)
    r = D.exquo(den).rem(phi)
    sign = (-1)**(n - len(parts))
    return tuple(sign * int(r.nth(i)) for i in range(phi.degree()))

def numerator_remainder(T):
    edges = list(T.edges())
    counts = Counter()
    for mask in range(1 << len(edges)):
        parent = list(range(n))
        def root(v):
            while parent[v] != v:
                v = parent[v]
            return v
        for i, (u, v) in enumerate(edges):
            if mask & (1 << i):
                parent[root(u)] = root(v)
        parts = tuple(sorted(Counter(root(v) for v in T).values()))
        counts[parts] += 1
    assert sum(counts.values()) == 512
    r = [0] * phi.degree()
    for parts, multiplicity in counts.items():
        for i, c in enumerate(signed_remainder(parts)):
            r[i] += multiplicity * c
    return tuple(r)

p = 998244353
z = pow(3, (p - 1) // 14, p)
assert pow(z, 14, p) == 1 and pow(z, 7, p) != 1 and pow(z, 2, p) != 1
assert int(phi.eval(z)) % p == 0 and int(D.eval(z)) % p != 0

tested, hits = Counter(), Counter()
remainders = set()
hit_edges = []
certificate = 1
for T in nx.nonisomorphic_trees(n):
    r = numerator_remainder(T)
    leaves = sum(d == 1 for _, d in T.degree())
    tested[leaves] += 1
    remainders.add(r)
    if not any(r):
        hits[leaves] += 1
        hit_edges.append(sorted(tuple(sorted(e)) for e in T.edges()))
    value = sum(c * pow(z, i, p) for i, c in enumerate(r)) % p
    certificate = certificate * value % p

assert sum(tested.values()) == 106
print("trees, exact Phi_14 hits, distinct remainders:",
      sum(tested.values()), len(hit_edges), len(remainders))
print("(leaves, tested, hits):", [(k, tested[k], hits[k]) for k in sorted(tested)])
print("(prime, primitive root of order 14, D_10(z), product of all (D_10 S_T)(z)) mod p:",
      (p, z, int(D.eval(z)) % p, certificate))
print("exact-hit edge lists:", hit_edges)
```
