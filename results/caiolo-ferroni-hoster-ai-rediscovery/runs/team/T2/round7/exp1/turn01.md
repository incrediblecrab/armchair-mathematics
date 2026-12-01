```python
from functools import cache
from itertools import combinations, product
from math import comb
import numpy as np
from scipy.sparse import csr_matrix

# Bit i-1 of a vector is its e_i coordinate. Switch bits ascend in this order.
base = sorted({1, 2, 4, 8, 16, 32, 64, 3, 9, 10, 11, 6, 5})
switch = [20, 17, 36, 33, 68, 65, 48, 104]
cols = base + switch
colbit = {v: 1 << j for j, v in enumerate(cols)}
assert len(colbit) == 21

@cache
def rank(bits):
    piv = [0] * 7
    r = 0
    while bits:
        b = bits & -bits
        bits ^= b
        v = cols[b.bit_length() - 1]
        while v:
            j = v.bit_length() - 1
            if not piv[j]:
                piv[j] = v
                r += 1
                break
            v ^= piv[j]
    return r

# Enumerate each ambient subspace once by reduced row echelon form.
# A space not spanned at the full mask cannot be spanned at any submask.
levels = [[] for _ in range(8)]
ambient = [0] * 8
for r in range(8):
    for pivots in combinations(range(7), r):
        choices = []
        for p in pivots:
            row = [1 << p]
            for j in range(p + 1, 7):
                if j not in pivots:
                    row += [x | (1 << j) for x in row]
            choices.append(row)
        for basis in product(*choices):
            pts = [0]
            for v in basis:
                pts += [x ^ v for x in pts]
            trace = sum(colbit.get(x, 0) for x in pts)
            ambient[r] += 1
            if rank(trace) == r:
                levels[r].append(trace)
assert ambient == [1, 127, 2667, 11811, 11811, 2667, 127, 1]
assert all(len(a) == len(set(a)) for a in levels)
print("ambient and full-mask flat counts by rank:", ambient, list(map(len, levels)), flush=True)

A = [np.array(a, dtype=np.int32) for a in levels]
inc = {(r, j): csr_matrix((A[r][:, None] & A[j]) == A[j], dtype=np.int64)
       for r in range(1, 8) for j in range(r)}
stable = [s for s in range(32) if not (s & (s << 1))]
local = sum(colbit.get(v, 0) for v in (5, 20, 17, 36, 33, 48, 53))
local_index = levels[3].index(local)
local_lines = inc[3, 2].getrow(local_index).indices.tolist()
local_checks = []
G, H, L, exceptional = {}, {}, {}, []

def complete(m):
    return sum(((m >> j) & 3) == 3 for j in (0, 2, 4))

priority = [m for m in range(256) if complete(m) >= 2]
assert len(priority) == 40
for m in priority + [m for m in range(256) if complete(m) < 2]:
    E = (1 << len(base)) - 1 | (m << len(base))
    flags = [np.ones((1, 1), dtype=np.int64)]
    aug = [np.ones((1, 1), dtype=np.int64)]
    for r in range(1, 8):
        live = np.array([rank(b & E) == r for b in levels[r]], dtype=bool)
        n = len(live)
        f = np.zeros((n, 1 << (r - 1)), dtype=np.int64)
        f[:, 0] = 1
        u = np.zeros((n, r + 1), dtype=np.int64)
        if r == 7:
            h = np.zeros_like(u)
        for j in range(r):
            I = inc[r, j]
            if j:
                f[:, 1 << (j - 1):1 << j] = I @ flags[j]
            # Independent subflat recursion, Props. 4.6 and 4.7.
            gap = r - j
            signed = ((-1) ** gap) * (I @ aug[j])
            for k in range(gap + 1):
                u[:, k:k + j + 1] -= signed
            if r == 7:
                h[:, gap:] += signed
        f[~live] = 0
        u[~live] = 0
        flags.append(f)
        aug.append(u)
        if r == 3 and (m & 15) == 15:
            lines = sum((levels[2][i] & E).bit_count() == 3 for i in local_lines)
            assert live[local_index] and lines == (4 if m & 64 else 2)
            local_checks.append((bool(m & 64), lines))
    h += aug[7]
    assert h[0, 7] == 0
    H[m] = tuple(map(int, h[0, :7]))
    beta = list(map(int, flags[7][0]))
    for i in range(6):
        b = 1 << i
        for t in range(64):
            if t & b:
                beta[t] -= beta[t ^ b]
    assert min(beta) >= 0
    g = tuple(sum(beta[63 ^ s] for s in stable if s.bit_count() == k)
              for k in range(4))
    G[m] = g
    expanded = tuple(sum(g[j] * comb(6 - 2*j, k-j) for j in range(4)
                         if 0 <= k-j <= 6-2*j) for k in range(7))
    assert expanded == H[m], (m, expanded, H[m])
    a, b, c, d = g
    L[m] = (d, a-b+c-d, -512*a+64*b-8*c+d, a)
    if min(L[m]) <= 0:
        import sympy as sp
        z = sp.Symbol("z")
        P = sp.Poly(a+b*z+c*z**2+d*z**3, z)
        disc = P.discriminant()
        Q = P.sqf_part()
        assert a > 0
        negatives = Q.count_roots(-sp.oo, 0)
        exceptional.append((m, g, disc, Q.degree(), negatives))
        if negatives < Q.degree():
            print("COUNTEREXAMPLE", m, [v for j,v in enumerate(cols) if E >> j & 1],
                  "gamma", g, "H", H[m], "disc", disc, "Sturm chain", Q.sturm(),
                  "negative count", negatives, flush=True)

for name, group in (("priority", priority), ("all", list(range(256)))):
    print(name, "masks", len(group), "distinct cubics", len({G[m] for m in group}),
          "L-coordinate minima", tuple(min(L[m][i] for m in group) for i in range(4)),
          "L failures", sum(min(L[m]) <= 0 for m in group))
print("exceptions (mask, gamma, discriminant, square-free degree, negative count):", exceptional)
print("local checks (switch on?, triangles):",
      {t: local_checks.count(t) for t in sorted(set(local_checks))})
for m in (0, 15, 79, 255):
    print("mask", m, "gamma", G[m], "dual Chow ascending", H[m])
for t in (0, 64):
    print("mixed difference for completing pairs 5 and 6 with a5,a6 already on;",
          "e5+e6 on?", bool(t),
          tuple(G[t+15][i]-G[t+7][i]-G[t+13][i]+G[t+5][i] for i in range(4)))
```
