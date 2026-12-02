```python
from itertools import accumulate, product
from math import comb
from operator import mul

lo, hi, Q = 7, 24, 12
D = (Q + 1) * hi
C = [[comb(i, j) for j in range(i + 1)] for i in range(D + 2)]

# A[a][b] counts suffixes after the initial pair (a,b).
def transfer(k):
    A = [[1] * (k - a + 1) for a in range(k + 1)]
    counts = {}
    for ell in range(3, hi + 1):
        p = [list(accumulate(row)) for row in A]
        A = [[p[b][k-a-b] for b in range(k-a+1)] for a in range(k+1)]
        if ell >= lo:
            counts[ell] = sum(map(sum, A))
    return counts

direct = [transfer(k) for k in range(hi + 4)]
for ell in (7, 8):
    for k in (1, 2):
        brute = sum(all(sum(x[j:j+3]) <= k for j in range(ell-2))
                    for x in product(range(k+1), repeat=ell))
        assert brute == direct[k][ell]

# F_ell is an Ehrhart polynomial of degree ell: interpolate in the
# integer-valued Newton basis, then check against unused transfer counts.
F = {}
for ell in range(lo, hi + 1):
    row = [direct[k][ell] for k in range(ell + 1)]
    delta = []
    while row:
        delta.append(row[0])
        row = [b-a for a, b in zip(row, row[1:])]
    F[ell] = [sum(map(mul, C[k], delta)) for k in range(D + 2)]
    assert all(F[ell][k] == vals[ell] for k, vals in enumerate(direct))

def certificate(n, m, q):
    d = n + m*q
    s = d - 3
    L = [a*b**q for a, b in zip(F[n][:d+2], F[m][:d+2])]
    w = [(-1)**j * v for j, v in enumerate(C[d+1])]
    h = [sum(map(mul, w, L[i::-1])) for i in range(d+2)]
    assert h[s+1:] == [0]*4 and h[:s+1] == h[s::-1] and h[s] == 1
    g = []
    for i in range(s//2 + 1):
        g.append(h[i] - sum(v*C[s-2*j][i-j] for j, v in enumerate(g)))
    return L, h[:s+1], g

print("q cases nonconstant_gamma_entries zeros negatives largest_index")
minimum = None
first_bad = None
for q in range(1, Q + 1):
    cases = entries = zeros = negatives = largest = 0
    for n in range(lo, hi + 1):
        for m in range(lo, hi + 1):
            if q == 1 and n > m:
                continue
            L, h, g = certificate(n, m, q)
            cases += 1
            r = len(g)-1
            entries += r
            largest = max(largest, r)
            zeros += g[1:].count(0)
            negatives += sum(v < 0 for v in g[1:])
            v = min(g[1:])
            key = (v, n, m, q, g.index(v, 1))
            if minimum is None or key < minimum:
                minimum = key
            if v < 0 and first_bad is None:
                i = next(i for i, x in enumerate(g) if x < 0)
                first_bad = (n, m, q, i, g[i], L[:i+1], h[:i+1], g[:i+1])
            if (n, m, q) == (7, 8, 1):
                print("S7 x S8: L through middle =", L[:r+1],
                      "full h* =", h, "gamma =", g)
            if (n, m) == (7, 8) and q in (2, 4, 8, 12):
                print("S7 x S8^q:", "q =", q, "i =", r,
                      "gamma_i =", g[-1])
    print(q, cases, entries, zeros, negatives, largest, flush=True)
print("minimum (gamma_i,n,m,q,i) =", minimum)
print("first negative certificate =", first_bad)
```
