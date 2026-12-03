```python
from math import comb, factorial
from fractions import Fraction
from itertools import accumulate
from bisect import bisect_left

def gaps(m):
    h = max(i for i in range(m + 1) if i**3 <= m*m)
    return h, 3*h//2, 2*h

pairs = [(m, m+g, j) for m in range(50, 91) for j, g in enumerate(gaps(m))]
N = max(n+1 for m, n, j in pairs)
T = 2*N-1
fac = [factorial(s) for s in range(T+1)]

# Gessel's Toeplitz determinants A_k(z) = sum_s u_k(s) z^s/(s!)^2.
# Differentiating the two-time determinant (z=ab) shifts a boundary
# row or column; Desnanot-Jacobi gives
# A_{k-1} A_{k+1} = A_k (z A_k')' - z (A_k')^2.
# In factorial-square normalization, pairing terms i and s+1-i
# on the right gives the squared binomial differences below.
W, V = [], []
for s in range(T+1):
    b = [comb(s, i) for i in range(s+1)]
    W.append([x*x for x in b])
    V.append([0]+[(b[i]-b[i-1])**2 for i in range(1, s//2+1)])

old = [1]+[0]*T
cur = [1]*(T+1)
U = [old[:N+1], cur[:N+1]]
for k in range(1, N):
    nxt = []
    for s in range(len(cur)-1):
        if s <= k+1:
            val = fac[s]
        else:
            val = cur[s+1] + sum(v*cur[i]*cur[s+1-i]
                                 for i, v in enumerate(V[s]) if i)
            val -= sum(W[s][i]*old[i]*nxt[s-i] for i in range(1, s+1))
        nxt.append(val)
    U.append(nxt[:N+1])
    old, cur = cur, nxt

P = [[1]] + [[0]+[U[k][s]-U[k-1][s] for k in range(1, s+1)]
             for s in range(1, N+1)]
for s in range(1, N+1):
    assert sum(P[s]) == fac[s] and min(P[s][1:]) > 0
    assert P[s][1] == P[s][-1] == 1
    assert U[2][s] == comb(2*s, s)//(s+1)
assert P[7] == [0, 1, 428, 2332, 1821, 421, 36, 1]

E = {}
for s in {i for m, n, j in pairs for i in (m-1, n)}:
    e = [(s+1)*U[k][s]-U[k][s+1] for k in range(s+1)]
    assert all(0 <= v <= (s+1)*p for v, p in zip(e, P[s]))
    assert [(s+1)*p+a-b for p,a,b in zip(P[s]+[0], [0]+e, e+[0])] == P[s+1]
    E[s] = e

def conv(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i+j] += x*y
    return out

best = [None]*3
endpoints = {}
counts = [0, 0, 0]  # negative, zero, positive D
boundary = [0, 0, 0]  # pairwise maximizer at low, interior, high
degree_min, degree_max = N*2, 0
for m, n, j in pairs:
    g = n-m
    B = conv(P[m-1], P[n])
    total = fac[m-1]*fac[n]
    cum = [100*t for t in accumulate(B)]
    assert cum[-1] == 100*total
    lo, hi = bisect_left(cum, total), bisect_left(cum, 99*total)
    degree_min, degree_max = min(lo, degree_min), max(hi, degree_max)
    F = [a-b for a,b in zip(conv(P[m-1], E[n]), conv(E[m-1], P[n]))]
    L, R = conv(P[m-1], P[n+1]), conv(P[m], P[n])
    local = None
    for d in range(lo, hi+1):
        flux = F[d]-F[d-1]
        base = (g+1)*B[d]
        D = L[d]-R[d]
        assert D == base-flux and base > 0
        counts[1 + (D > 0) - (D < 0)] += 1
        ratio = Fraction(flux, base)
        if local is None or ratio > local[0]:
            local = (ratio, m, n, d, lo, hi, flux, base, L[d], R[d], D)
    boundary[0 if local[3] == lo else 2 if local[3] == hi else 1] += 1
    if best[j] is None or local[0] > best[j][0]:
        best[j] = local
    if m in (50, 70, 90):
        endpoints[m, j] = (local[3], float(local[0]))

print("pairs, degree extrema, D sign counts (-,0,+):",
      len(pairs), (degree_min, degree_max), counts)
print("pair maximizers (lower endpoint, interior, upper endpoint):", boundary)
for j, r in enumerate(best):
    print("gap class", j, "best (m,n,d,lo,hi):", r[1:6], "ratio approx:", float(r[0]))
print("sample (m,gap class) -> (maximizing degree, ratio approx):", endpoints)
r = max(best, key=lambda a: a[0])
print("global (m,n,d,lo,hi):", r[1:6])
for label, value in zip(("signed flux", "(g+1)B", "left", "right", "D"), r[6:]):
    print(label, value)
print("exact reduced maximum:", r[0])
```
