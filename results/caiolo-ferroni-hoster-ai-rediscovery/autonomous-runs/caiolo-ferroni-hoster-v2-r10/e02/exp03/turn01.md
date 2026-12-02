```python
from itertools import combinations
from math import comb, prod
import numpy as np
import sympy as sp

N = 10
levels = [[(d, h, e) for h in range(d + 1)
           for e in ((1, 2) if h else (1,))] for d in range(N + 1)]
points = {(0, 0, 1): 0}
spanned = {(0, 0, 1): True}
adj = {}

for d in range(1, N + 1):
    v = (np.arange(1, 3**d)[:, None] // (3**np.arange(d))) % 3
    v = v[v[np.arange(len(v)), (v != 0).argmax(axis=1)] == 1]
    assert len(v) == (3**d - 1) // 2
    A = np.zeros((len(levels[d-1]), len(levels[d])), dtype=object)
    for j, T in enumerate(levels[d]):
        _, h, e = T
        diag = np.zeros(d, dtype=np.int64)
        diag[:h] = 1
        if h:
            diag[h-1] = e
        q = ((v != 0) @ diag) % 3
        points[T] = int(np.count_nonzero(q == 1))
        cuts_rad = (v[:, h:] != 0).any(axis=1)
        c0, c1, c2 = map(int, np.bincount(q[~cuts_rad], minlength=3))
        # A normal cutting the radical preserves the nonsingular quotient.
        # Otherwise remove a hyperbolic plane or a line of norm 1 or 2.
        for count, rank, det in (
            (int(cuts_rad.sum()), h, e), (c0, h-2, -e % 3),
            (c1, h-1, e), (c2, h-1, 2*e % 3)
        ):
            if count:
                A[levels[d-1].index((d-1, rank, det)), j] += count
        assert sum(A[:, j]) == len(v)
        spanned[T] = all(points[S] < points[T] for i, S in enumerate(levels[d-1])
                         if A[i, j])
        assert spanned[T] == (h >= 3 or (h in (1, 2) and e == 1))
    adj[d] = A

ambient = {}
for i in range(N + 1):
    C = np.eye(len(levels[i]), dtype=object)
    ambient[i, i] = C
    for j in range(i+1, N+1):
        C = C @ adj[j]
        divisor = (3**(j-i) - 1) // 2
        assert np.all(C % divisor == 0)
        C = C // divisor
        gaussian = prod(3**(j-k)-1 for k in range(i)) // prod(3**(i-k)-1 for k in range(i))
        assert np.all(C.sum(axis=0) == gaussian)
        ambient[i, j] = C

keep = [[i for i, T in enumerate(L) if spanned[T]] for L in levels]
types = [L[i] for L, K in zip(levels, keep) for i in K]
dim = [T[0] for T in types]
sl = [slice(dim.index(d), dim.index(d) + len(keep[d])) for d in range(N+1)]
Z = np.zeros((len(types), len(types)), dtype=object)
for (i, j), C in ambient.items():
    Z[sl[i], sl[j]] = C[np.ix_(keep[i], keep[j])]
for j, T in enumerate(types[1:], 1):
    assert Z[1, j] == points[T]

M = np.eye(len(types), dtype=object)
for j in range(1, len(types)):
    M[:j, j] = -(M[:j, :j] @ Z[:j, j])
assert np.array_equal(M @ Z, np.eye(len(types), dtype=object))

# Solve the bottom row of H* (-bar(kappa)) = I in increasing dimension.
H = [[1]]
for j in range(1, len(types)):
    r = dim[j]
    out = [0]*r
    for i in range(j):
        if not Z[i, j]:
            continue
        gap = r - dim[i]
        c = [0]*(gap+1)
        for k in range(i, j+1):
            c[dim[k]-dim[i]] += M[i, k] * Z[k, j]
        assert sum(c) == 0
        b = 0
        for a in range(gap):
            b -= (-1)**gap * c[a]  # coefficient after division by x-1
            for m, val in enumerate(H[i]):
                out[a+m] += b*val
    assert out == out[::-1] and out[0] == (-1)**r * M[0, j]
    H.append(out)

# Independent flag-h check (Theorem 4.9) on the same flat incidences.
prefix = [(0, np.array([1], dtype=object))]
for mask in range(1, 1 << (N-1)):
    k = mask.bit_length()
    p, row = prefix[mask ^ (1 << (k-1))]
    prefix.append((k, row @ Z[sl[p], sl[k]]))

t = sp.symbols("t")
results = {}
positive_minors = 0
for n in (9, 10):
    d = n-1
    beta = [row @ Z[sl[p], sl[n]] for p, row in prefix[:1 << d]]
    for bit in range(d):
        for mask in range(1 << d):
            if mask & (1 << bit):
                beta[mask] = beta[mask] - beta[mask ^ (1 << bit)]
    stable = [s for s in range(1 << (d-1)) if not (s & (s << 1))]
    for h in range(6, n+1):
        for e in (1, 2):
            T = (n, h, e)
            j = types.index(T)
            g = []
            for k in range(5):
                g.append(int(H[j][k] - sum(g[a]*comb(d-2*a, k-a) for a in range(k))))
            assert g == [sum(beta[((1 << d)-1) ^ s][j-sl[n].start]
                             for s in stable if s.bit_count() == k) for k in range(5)]
            assert min(g) > 0
            P = sp.Poly.from_list(g[::-1], t)
            mon = P.monic().all_coeffs()
            s = [sp.Integer(4)]
            for k in range(1, 7):
                s.append(-sum(mon[i]*s[k-i] for i in range(1, min(k-1, 4)+1))
                         - (k*mon[k] if k <= 4 else 0))
            A = sp.Matrix(4, 4, lambda i, j: s[i+j])
            bad, zeros = [], []
            for m in range(1, 5):
                for I in combinations(range(4), m):
                    det = A.extract(I, I).det()
                    if det < 0:
                        bad.append((I, det))
                    elif det == 0:
                        zeros.append(I)
                    else:
                        positive_minors += 1
            print("T", T, "points", points[T], "G ascending", g,
                  "negative minors", len(bad), "zero minors", len(zeros))
            if bad:
                print("COUNTEREXAMPLE", T, "H* ascending", H[j],
                      "Hermite indices and determinant", bad[0])
            results[T] = (P, not bad and not zeros)

print("Strictly positive principal minors:", positive_minors, "/", 15*len(results))
if all(pd for P, pd in results.values()):
    boxes = {T: [ab for ab, m in P.intervals(eps=sp.Rational(1, 10000))]
             for T, (P, _) in results.items()}
    for group in ((9, 10), (9,), (10,)):
        keys = [T for T in results if T[0] in group]
        probes = []
        for i in range(3):
            lo = max(boxes[T][i][1] for T in keys)
            hi = min(boxes[T][i+1][0] for T in keys)
            for b in range(1, 1001):
                a = sp.ceiling(b*hi)-1
                if a > b*lo:
                    probes.append(sp.Rational(a, b))
                    break
        if len(probes) == 3:
            margins = [min((-1)**(i+1) * p.q**4 * results[T][0].eval(p)
                           for T in keys) for i, p in enumerate(probes)]
            assert min(margins) > 0
            print("Ranks", group, "common separators", probes,
                  "min sign-adjusted denominator-cleared evaluations", margins)
            if len(group) == 2:
                break
```
