```python
from math import comb
from functools import cache

def tails(m):
    t = [0] * (m + 2)
    for i in range(m, -1, -1):
        t[i] = t[i + 1] + comb(m, i)
    return t

T = [tails(m) for m in range(153)]

def katona(m, p):
    e = (m - p) % 2
    return T[m-e][(m-e+p)//2] << e

@cache
def product(n, p):
    return max(katona(l, p) * katona(n-l, p) for l in range(p, n//2 + 1))

# Test a slice-wise obstruction: if i+j >= m+p, log-concavity
# bounds T(m,i)T(m,j) by the product at the balanced thresholds.
count, ties = [0, 0], [0, 0]
best = [None, None]
for h in range(2, 25):
    C = [comb(h, z) for z in range(h+1)]
    for p in range(2, h+1):
        s = (h+p+1)//2
        for d in range(h-s+1):
            for b in range(s, h-d+1):
                a = h-d-b
                J = tuple(range(a+1)) + tuple(range(s, b+1))
                lam = [max(j for j in J if j <= z) for z in range(h+1)]
                assert max(x+y for x, y in zip(lam, reversed(lam))) <= h-d
                for m in range(h, 65):
                    u = m+h+p-d
                    k = u//2
                    if u % 2 or not h <= k <= m:
                        continue
                    n = 2*m+h
                    e = (m-p) % 2
                    r = m+e
                    v = [T[m][k-j] for j in lam]
                    mid = T[m][(m+p)//2] * T[m][(m+p+1)//2]
                    slices = [x*y for x, y in zip(v, reversed(v))]
                    assert max(slices) <= mid
                    N = sum(c*x for c, x in zip(C, slices))
                    U = katona(r, p)**2 << (n-2*r)
                    B = product(n, p)
                    assert N <= (mid << h) <= U <= B
                    count[e] += 1
                    ties[e] += N == B
                    if best[e] is None or N*best[e][1] > best[e][0]*B:
                        best[e] = (N, B, dict(n=n, p=p, h=h, m=m, d=d,
                                              k=k, J=J, N_minus_B=N-B))
for e in range(2):
    print("parity(m-p)", e, "tested", count[e], "ties", ties[e],
          "largest N/B (exact numerator, denominator, parameters)", best[e])
```
