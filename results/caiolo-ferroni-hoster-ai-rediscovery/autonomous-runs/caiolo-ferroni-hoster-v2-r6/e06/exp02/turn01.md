```python
from itertools import permutations, product
from math import comb, prod
from collections import Counter
import numpy as np
import sympy as sp

x = sp.Symbol("x")
edges = (3, 6, 12, 9)  # bit masks for 01, 12, 23, 30
C = np.array([[comb(i, j) for j in range(10)] for i in range(10)], dtype=np.int64)

def compute(n, a, eps):
    shape = tuple(v + 1 for v in n)
    grid = np.indices(shape)
    rank = np.full(shape, 9, dtype=np.int64)
    for J in range(16):
        p = 4 * J.bit_count() - sum(
            w for edge, w in zip(edges, (a, 1, 1, 1)) if J & edge == edge
        ) - eps * int(all(J & edge for edge in edges))
        np.minimum(rank, p + sum(grid[i] for i in range(4) if not J >> i & 1), out=rank)
    assert rank[n] == 9
    flat = np.ones(shape, dtype=bool)
    for i in range(4):
        lo, hi = [slice(None)] * 4, [slice(None)] * 4
        lo[i], hi[i] = slice(None, -1), slice(1, None)
        flat[tuple(lo)] &= rank[tuple(lo)] < rank[tuple(hi)]

    B = [np.argwhere(flat & (rank == j)) for j in range(10)]
    assert len(B[0]) == len(B[9]) == 1
    # D[h][b,T] counts flags with internal ranks T strictly below one flat b.
    # All summands are nonnegative. Any flag refines to a full flag, and
    # choosing one element at each of its first h-1 steps encodes that flag.
    assert sum(n)**8 < 2**63
    D = [None]
    for h in range(1, 10):
        row = np.ones((len(B[h]), 1 << (h - 1)), dtype=np.int64)
        for j in range(1, h):
            W = np.ones((len(B[h]), len(B[j])), dtype=np.int64)
            for i in range(4):
                W *= C[B[h][:, i, None], B[j][None, :, i]]
            row[:, 1 << (j - 1):1 << j] = W @ D[j]
        D.append(row)

    beta = list(map(int, D[9][0]))
    for i in range(8):
        for T in range(256):
            if T & (1 << i):
                beta[T] -= beta[T ^ (1 << i)]
    g = [0] * 5
    for S in range(128):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[255 ^ S]
    # Independent constant check: subset expansion of the characteristic polynomial.
    mu = sum((-1)**sum(b) * prod(comb(v, u) for v, u in zip(n, b))
             for b in map(lambda t: tuple(map(int, t)), np.argwhere(rank == 9)))
    assert g[0] == -mu
    H = tuple(sum(g[j] * comb(8 - 2*j, k - j) for j in range(5)
                  if 0 <= k - j <= 8 - 2*j) for k in range(9))
    return tuple(g), H, int(rank[n[:3] + (0,)])

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(H):
    p = sp.Poly.from_list(H[::-1], gens=x, domain=sp.QQ)
    s = p.sturm()
    return (p.sqf_part().degree(),
            variations([(-1)**q.degree() * q.LC() for q in s]),
            variations([q.TC() for q in s]),
            variations([q.LC() for q in s]))

seed = (4, 4, 4, 4)
corners = list(product((1, 2), (0, 1)))
sizes = [seed] + list(permutations((4, 5, 7, 9)))
results, certificates = {}, {}
signature = Counter()
for n in sizes:
    for a, eps in corners:
        g, H, triple = compute(n, a, eps)
        results[n, a, eps] = g
        if H not in certificates:
            certificates[H] = sturm(H)
        cert = certificates[H]
        signature[cert] += 1
        if n == seed or cert != (8, 8, 0, 0):
            print("n,a,eps", n, a, eps, "rank012", triple, "gamma", g,
                  "H_ascending", H, "(sqdegree,V-inf,V0,V+inf)", cert, flush=True)

def mixed(n):
    return tuple(d-c-b+a for a,b,c,d in zip(*(results[n,*k] for k in corners)))

print("seed mixed gamma (21-20-11+10)", mixed(seed))
print("permutation mixed constant range", min(mixed(n)[0] for n in sizes[1:]),
      max(mixed(n)[0] for n in sizes[1:]))
print("Sturm signatures with multiplicity", dict(signature))
print("distinct H overall", len(certificates), "per permutation corner",
      {c: len({results[n,*c] for n in sizes[1:]}) for c in corners})
for k in range(16, -5, -1):
    u, v = -(2**max(0, -k)), 2**max(0, k)
    vals = [sum(t*u**j*v**(4-j) for j,t in enumerate(g)) for g in results.values()]
    print("gamma probe", (u,v), "min,max cleared values", min(vals), max(vals))
```
