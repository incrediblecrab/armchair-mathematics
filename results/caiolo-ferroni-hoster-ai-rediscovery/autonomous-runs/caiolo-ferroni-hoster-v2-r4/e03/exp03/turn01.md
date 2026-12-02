```python
from itertools import combinations, permutations
from fractions import Fraction
from math import comb
import numpy as np
import sympy as sp

perms = list(permutations(range(3)))
def canonical(bars):
    return min(tuple(sorted(3*p[j if flip else i] + q[i if flip else j]
                            for i, j in map(lambda e: divmod(e, 3), bars)))
               for p in perms for q in perms for flip in (False, True))

orbits = {}
for k in (2, 3, 4):
    for bars in combinations(range(9), k):
        rep = canonical(bars)
        orbits[rep] = orbits.get(rep, 0) + 1
assert sum(orbits.values()) == 246
star, matching = (0, 1, 2), (0, 4, 8)
order = [star, matching] + sorted(orbits.keys() - {star, matching}, key=lambda a: (len(a), a))

def compute(bars):
    bodies = [(0, 1, 2, 3), (0, 4, 5, 6)]
    edges = [e for body in bodies for e in combinations(body, 2)]
    edges += [(1 + e//3, 4 + e%3) for e in bars]
    m, N = len(edges), 1 << len(edges)
    masks = np.arange(N, dtype=np.int32)
    size = np.fromiter((i.bit_count() for i in range(N)), np.uint8, count=N)
    def induced(U):
        return sum(1 << i for i, (a, b) in enumerate(edges) if U >> a & 1 and U >> b & 1)

    independent = np.ones(N, dtype=bool)
    for U in range(128):
        n = U.bit_count()
        if n >= 2:
            J = induced(U)
            if J.bit_count() > 2*n - 3:
                independent &= size[masks & J] <= 2*n - 3
    rank = np.where(independent, size, np.uint8(0))
    for i in range(m):
        b = 1 << i
        A = rank.reshape(-1, 2*b)
        np.maximum(A[:, b:], A[:, :b], out=A[:, b:])
    R = int(rank[-1])
    assert R == 11 and np.array_equal(rank == size, independent)

    mixed = 0
    for vertices in combinations(range(7), 4):
        J = induced(sum(1 << v for v in vertices))
        if vertices not in bodies and J.bit_count() == 6:
            assert rank[J] == 5 and all(independent[J ^ (1 << i)] for i in range(m) if J >> i & 1)
            mixed += 1
    if bars in (star, matching):
        assert mixed == (4 if bars == star else 0)

    flat = np.ones(N, dtype=bool)
    for i in range(m):
        b = 1 << i
        A = rank.reshape(-1, 2*b)
        flat.reshape(-1, 2*b)[:, :b] &= A[:, :b] < A[:, b:]
    levels = [np.flatnonzero(flat & (rank == s)) for s in range(R+1)]
    assert levels[0].tolist() == [0] and levels[R].tolist() == [N-1]

    # h_F starts at (-x)^corank. Each rank-s upper flat contributes
    # -(-1)^j (1+...+x^j) h_T to each strict subflat of rank s-j.
    h = np.zeros((R+1, N), dtype=np.int64)
    for s, F in enumerate(levels):
        h[R-s, F] = (-1)**(R-s)
    for s in range(R, 0, -1):
        T = levels[s]
        w = max(1, R-s)
        v = h[:, T]
        assert not v[w:].any() and np.array_equal(v[:w], v[:w][::-1])
        bound = len(T) * int(np.abs(v[:w]).max())
        assert int(np.abs(h).max()) + (R+1)*bound < 2**63
        z = np.zeros((w, N), dtype=np.int64)
        z[:, T] = v[:w]
        for i in range(m):
            b = 1 << i
            A = z.reshape(w, -1, 2*b)
            A[:, :, :b] += A[:, :, b:]
        for f in range(s):
            j, F = s-f, levels[f]
            delta = -((-1)**j) * z[:, F]
            for shift in range(j+1):
                h[shift:shift+w, F] += delta

    H = list(map(int, h[:R, 0]))
    assert h[R, 0] == 0 and H == H[::-1]
    spanning = size[rank == R]
    mu = len(spanning) - 2*int(np.count_nonzero(spanning % 2))
    assert H[0] == (-1)**R * mu
    d, g = R-1, []
    for k in range(d//2 + 1):
        g.append(H[k] - sum(c*comb(d-2*j, k-j) for j, c in enumerate(g)))
    assert all(H[k] == sum(c*comb(d-2*j, k-j) for j, c in enumerate(g)
                           if 0 <= k-j <= d-2*j) for k in range(d+1))
    return g, list(map(len, levels)), mixed

t = sp.symbols("t")
def certify(g):
    P = sp.Poly.from_list(g[::-1], t)
    d = P.degree()
    c = [sp.Rational(a, P.LC()) for a in P.all_coeffs()]
    sums = [d]
    for k in range(1, 2*d-1):
        sums.append(-sum(c[j]*sums[k-j] for j in range(1, min(k-1, d)+1))
                    - (k*c[k] if k <= d else 0))
    M = sp.Matrix(d, d, lambda i, j: sums[i+j])
    leading = [sp.sign(M[:k, :k].det()) for k in range(1, d+1)]
    if not all(s == 1 for s in leading):
        for k in range(1, d+1):
            for I in combinations(range(d), k):
                minor = M.extract(I, I).det()
                if minor < 0:
                    print("NEGATIVE HERMITE MINOR", I, minor)
                    return
    print("Hermite leading signs", leading, "distinct negative roots",
          P.sqf_part().count_roots(-sp.oo, 0), flush=True)

results = []
for bars in order:
    g, counts, mixed = compute(bars)
    results.append(g)
    label = ",".join(f"{e//3+1}{e%3+1}" for e in bars)
    print("bars", label, "orbit", orbits[bars], "mixed K4", mixed,
          "flats", sum(counts), "Gamma ascending", g, flush=True)
    certify(g)

# Seek four shared rational separators between the five negative roots.
# Return b^5 Gamma(-a/b), without floating-point operations.
def scaled(g, u):
    a, b = u.numerator, u.denominator
    return sum(c*(-a)**j*b**(5-j) for j, c in enumerate(g))

if all(len(g) == 6 and g[0] > 0 and g[5] > 0 for g in results):
    for budget in (8, 16, 32, 64, 128, 256):
        points = sorted({Fraction(a, b) for a in range(1, budget)
                         for b in range(1, budget+1-a)})
        separators = []
        for u in points:
            sign = (-1)**(len(separators)+1)
            vals = [sign*scaled(g, u) for g in results]
            if min(vals) > 0:
                separators.append((-u, sign, min(vals)))
                if len(separators) == 4:
                    break
        if len(separators) == 4:
            print("Common separators (t, sign, minimum signed cleared value):",
                  [(str(u), s, v) for u, s, v in separators])
            print("Minimum Gamma(0), minimum leading coefficient:",
                  min(g[0] for g in results), min(g[5] for g in results))
            break
```
