```python
from math import comb
from functools import cache

@cache
def C(n, j):
    return comb(n, j)

def half_fibers(m, k):
    n = 2*m - 1
    u = m*k
    stars = [1]
    for v in range(1, u + 1):
        stars.append(stars[-1] * (v + n - 1) // v)
    row = [0] * (k//2 + 1)
    for a in range(u//(k+1) + 1):
        shift = u - a*(k+1)
        w = (-1)**a * C(n, a)
        for j in range(min(shift, k//2) + 1):
            row[j] += w * stars[shift-j]
    assert min(row) > 0
    return row

def ordinary(m, k):
    n = 2*m
    return sum((-1)**a * C(n, a) * comb(m*k-a*(k+1)+n-1, n-1)
               for a in range(m*k//(k+1) + 1))

def transform(L, q):
    s = 2*q
    h, g = [], []
    for i in range(q+1):
        h.append(sum((-1)**a * C(s+2, a) * L[i-a] for a in range(i+1)))
        g.append(h[i] - sum(C(s-2*a, i-a) * g[a] for a in range(i)))
    return h, g

Q = 96
zeros, neg = [], []
cases = coefficients = 0
for m in range(2, Q+2):
    R = Q//(m-1)
    if R >= 2:
        rows = [half_fibers(m, k) for k in range(R*(m-1)+1)]
    for r in range(1, R+1):
        q = r*(m-1)
        if r == 1:
            L = [ordinary(m, k) for k in range(q+1)]
            if R >= 2:
                assert all(L[k] == 2*sum(row) - (row[-1] if k%2 == 0 else 0)
                           for k, row in enumerate(rows[:q+1]))
        else:
            L = []
            for k, row in enumerate(rows[:q+1]):
                powers = [b**r for b in row]
                L.append(2*sum(powers) - (powers[-1] if k%2 == 0 else 0))
        h, g = transform(L, q)
        cases += 1
        coefficients += len(g)
        zeros.extend((m, r, i) for i, v in enumerate(g) if v == 0)
        if min(g) < 0:
            neg.append((m, r))
            if len(neg) == 1:
                print("FIRST NEGATIVE: m,r,L,h_lower,gamma", m, r, L, h, g, flush=True)
        if m <= 5 and r <= 4:
            print("m,r,penultimate,top", m, r, g[-2], g[-1])
        if (m,r) in {(2,2), (2,3), (3,1), (3,2)}:
            print("example m,r,L,h_lower,gamma", m, r, L, h, g)
print("bound r*(m-1) <=", Q, "cases", cases, "coefficients", coefficients)
print("zero (m,r,i)", zeros)
print("negative cases", neg)
```
