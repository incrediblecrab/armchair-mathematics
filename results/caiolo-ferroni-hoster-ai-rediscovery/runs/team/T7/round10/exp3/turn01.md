```python
from itertools import product
from math import comb, factorial
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix

# Face order: x=0, x=1, y=0, y=1, z=0, z=1. State 4 means full.
faces = [sum(1 << v for v in range(8) if ((v >> axis) & 1) == side)
         for axis in range(3) for side in range(2)]
states = np.array(list(product(range(5), repeat=6)), dtype=np.int16)
rank = np.full(len(states), 8, dtype=np.int16)
for mask in range(64):
    union = 0
    outside = np.zeros(len(states), dtype=np.int16)
    for i, face in enumerate(faces):
        if mask & (1 << i):
            union |= face
        else:
            outside += states[:, i]
    np.minimum(rank, outside + union.bit_count(), out=rank)

flat = np.ones(len(states), dtype=bool)
for i in range(6):
    ix = np.flatnonzero(states[:, i] < 4)
    flat[ix] &= rank[ix + 5**(5-i)] > rank[ix]
F = [states[flat & (rank == r)] for r in range(9)]
assert len(F[0]) == len(F[8]) == 1
print("Flat count-vector types by rank:", [len(a) for a in F])
families = {"corner": (0, 2, 4), "opposite": (0, 1, 2)}
for name, triple in families.items():
    idx = sum(4 * 5**(5-i) for i in triple)
    print(name, "rank of abundant faces:", int(rank[idx]))

edges = {}
for r in range(2, 9):
    for p in range(1, r):
        a, b = np.nonzero(np.all(F[r][:, None, :] >= F[p][None, :, :], axis=2))
        edges[r, p] = a, b, F[r][a], F[p][b]

def gamma(triple, k):
    caps = [k if i in triple else 4 for i in range(6)]
    choose = np.zeros((6, 5, 5), dtype=np.int64)
    for i, n in enumerate(caps):
        sizes = [0, 1, 2, 3, n]
        for a in range(5):
            for b in range(a+1):
                choose[i, a, b] = comb(sizes[a], sizes[b])

    # Columns are rank masks of chains strictly inside [bottom, upper].
    # Counts fit int64: each chain at fixed ranks extends to a maximal
    # flag, determined by at most seven ordered elements.
    dp = {}
    for r in range(1, 9):
        dp[r] = np.ones((len(F[r]), 1 << (r-1)), dtype=np.int64)
        for p in range(1, r):
            a, b, upper, lower = edges[r, p]
            w = np.ones(len(a), dtype=np.int64)
            for i in range(6):
                w *= choose[i, upper[:, i], lower[:, i]]
            W = csr_matrix((w, (a, b)), shape=(len(F[r]), len(F[p])))
            dp[r][:, 1 << (p-1):1 << p] = W @ dp[p]
    f = dp[8][0]
    assert f[1] == sum(caps) and f[2] == comb(sum(caps), 2)
    h = list(map(int, f))
    for i in range(7):
        bit = 1 << i
        for m in range(128):
            if m & bit:
                h[m] -= h[m ^ bit]
    assert min(h) >= 0
    g = [0]*4
    for s in range(64):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[127 ^ s]

    # Independent constant-term check: sum (-1)^|A| over spanning A.
    w = np.ones(len(states), dtype=np.int64)
    for i, n in enumerate(caps):
        signed = [(-1)**j * comb(n, j) for j in range(4)] + [comb(n-1, 3)]
        w *= np.array(signed, dtype=np.int64)[states[:, i]]
    assert g[0] == int(w[rank == 8].sum())
    return tuple(g)

u = sp.symbols("u")  # k-4
basis = [sp.prod(u-i for i in range(j))/sp.Integer(factorial(j)) for j in range(10)]
allpolys = {}
for name, triple in families.items():
    vals = [gamma(triple, k) for k in range(4, 15)]
    print(name, "G ascending at k=4,5,13:", vals[0], vals[1], vals[9], flush=True)
    polys = []
    for col in zip(*vals):
        d = list(col[:10])
        newton = []
        while d:
            newton.append(d[0])
            d = [y-x for x, y in zip(d, d[1:])]
        P = sp.Poly(sum(c*b for c, b in zip(newton, basis)), u, domain=sp.QQ)
        assert P.eval(10) == col[10]
        print("Newton", len(polys), newton)
        polys.append(P)
    allpolys[name] = polys
    A, B, C, D = polys
    disc = B**2*C**2 - 4*A*C**3 - 4*B**3*D - 27*A**2*D**2 + 18*A*B*C*D
    print("Degrees in k:", [p.degree() for p in polys], "discriminant:", disc.degree())
    print("At k=4 discriminant:", disc.eval(0))
    print("Minimum ordinary coefficient in u, for A,B,C,D,disc:",
          [min(p.all_coeffs()) for p in [*polys, disc]], flush=True)
    dz = disc.clear_denoms(convert=True)[1]
    roots = dz.intervals(eps=sp.Rational(1, 64))
    print("All discriminant root intervals in k (with multiplicities):",
          [((lo+4, hi+4), m) for (lo, hi), m in roots], flush=True)

print("Opposite minus corner, factored in u=k-4:")
for p, q in zip(allpolys["opposite"], allpolys["corner"]):
    print(sp.factor((p-q).as_expr()))
```
