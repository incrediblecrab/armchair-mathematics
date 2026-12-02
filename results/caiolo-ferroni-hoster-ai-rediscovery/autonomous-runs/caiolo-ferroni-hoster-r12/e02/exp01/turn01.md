```python
from itertools import product
from math import comb
from collections import Counter
import numpy as np
import sympy as sp

dims = (2,) * 6 + (8, 6, 5)
states = list(product(*(range(n) for n in dims)))
params = [p for p in product(range(1, 8), range(1, 6), range(1, 5))
          if 3 + sum(p) >= 9]
t = sp.Symbol("t")

def mask(s):
    return sum(1 << (int(i) - 1) for i in s)

def gamma_table(pappus):
    lines = {mask(s) for s in "123 456 157 247 168 348 269 359".split()}
    if pappus:
        lines.add(mask("789"))
    rank = [2 if m in lines else min(3, m.bit_count()) for m in range(512)]
    corank = np.full(len(states), -1, dtype=int)
    for i, u in enumerate(states):
        m = sum(1 << j for j, v in enumerate(u) if v)
        if all(rank[m ^ (1 << j)] == rank[m] for j, v in enumerate(u) if v == 1):
            corank[i] = sum(u) - rank[m]
    R = int(corank.max())
    levels = [np.flatnonzero(corank == k) for k in range(R + 1)]
    H = np.zeros((len(states), R + 1), dtype=object)
    for k, rows in enumerate(levels):
        H[rows, k] = (-1)**k  # right side Z of A H = Z

    for k in range(R):
        rows = levels[k]
        width = max(1, k)
        assert not np.any(H[rows, width:])
        src = np.zeros((len(states), width), dtype=object)
        src[rows] = H[rows, :width]

        # Each coordinate transform counts choices of labeled copies of T in U.
        tensor = src.reshape(dims + (width,))
        for axis, n in enumerate(dims):
            v = np.moveaxis(tensor, axis, 0)
            for i in range(n - 1, 0, -1):
                for j in range(i):
                    b = comb(i, j)
                    v[i] += v[j] if b == 1 else b * v[j]

        for r in range(k + 1, R + 1):
            target = levels[r]
            gap = r - k
            term = src[target] if gap % 2 else -src[target]
            for shift in range(gap + 1):
                H[target, shift:shift + width] += term

    result = {}
    for p in [(1, 1, 1)] + params:
        i = np.ravel_multi_index((1,) * 6 + p, dims)
        r = 3 + sum(p)
        assert corank[i] == r and not np.any(H[i, r:])
        h = [int(x) for x in H[i, :r]]
        assert h == h[::-1]
        a, b, c = p
        assert h[0] == 8 + 8*(a+b+c) + 5*(a*b+b*c+c*a) + (0 if pappus else a*b*c)
        d = r - 1
        g = []
        for j in range(d // 2 + 1):
            g.append(h[j])
            for s in range(d - 2*j + 1):
                h[j+s] -= g[j] * comb(d - 2*j, s)
        assert not any(h)
        result[p] = g
    return result, sum(map(len, levels))

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    G = sp.Poly.from_list(g[::-1], gens=t, domain=sp.ZZ)
    Q = G.exquo(G.gcd(G.diff())).to_field()
    A, B = Q, Q.diff()
    seq = [A]
    while not B.is_zero:
        seq.append(B)
        rem = -A.rem(B)
        # Strip only positive content, preserving the Sturm signs.
        A, B = B, rem.primitive()[1] if not rem.is_zero else rem
    vinf = variations([(-1)**f.degree() * f.LC() for f in seq])
    vzero = variations([f.TC() for f in seq])
    return G.degree(), Q.degree(), vinf, vzero

P, nP = gamma_table(True)
N, nN = gamma_table(False)
print("matched parameters:", len(params), "retained occupancy types:", nP, nN)
print("control (1,1,1), ascending G coefficients:", P[1,1,1], N[1,1,1])
print("matched pairs by dual rank:", sorted(Counter(3+sum(p) for p in params).items()))
for label, table in [("Pappus", P), ("non-Pappus", N)]:
    hist = Counter()
    for p in params:
        g = table[p]
        deg, sqdeg, vi, vz = sturm(g)
        hist[deg, sqdeg, vi, vz] += 1
        if vi - vz < sqdeg:
            print("DEFICIT", label, p, "G ascending", g,
                  "deg Q", sqdeg, "V(-inf),V(0)", vi, vz, flush=True)
        if p in [(2,2,2), (7,5,4)]:
            print("sample", label, p, "G ascending", g, "Sturm", (vi,vz))
    print(label, "(deg G, deg Q, V(-inf), V(0)) frequencies:", sorted(hist.items()))
assert all(N[p][0] - P[p][0] == p[0]*p[1]*p[2] for p in params)
print("pairs with non-Pappus G strictly larger in every coefficient:",
      sum(all(y > x for x, y in zip(P[p], N[p])) for p in params))
```
