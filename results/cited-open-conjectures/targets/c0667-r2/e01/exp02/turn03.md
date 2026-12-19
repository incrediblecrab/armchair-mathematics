```python
from fractions import Fraction
from functools import lru_cache
import numpy as np
from sympy import Poly, ZZ, symbols

# Close the 25 unresolved cases and identify the closest comparison through n=40.
# Floating-point eigenvalues only suggest endpoints; all certificates use integers.
x = symbols("x")
X = Poly(x, x, domain=ZZ)
I = X**0
V = X**2 - I
p = [I, X]
for j in range(2, 41):
    p.append(X*p[-1] - p[-2])
S = 10**14

def characteristic(m, a, b):
    d = (X if a else I)*(V if b else I)
    u = 0*I
    if a:
        u += a*d.exquo(X)
    if b:
        u += b*X*d.exquo(V)
    f = d*d*p[m] - 2*d*u*p[m-1] + u*u*p[m-2]
    return f * X**(2*max(0, a-1)) * V**(2*max(0, b-1))

def count_gt(scaled_coeffs, t):
    # Synthetic division gives the Taylor coefficients at t in ascending
    # order. For a real-rooted polynomial Descartes' variation is exact.
    q = scaled_coeffs.copy()
    last = changes = 0
    while q:
        for j in range(1, len(q)):
            q[j] += t*q[j-1]
        z = q.pop()
        if z:
            sign = 1 if z > 0 else -1
            changes += bool(last and last != sign)
            last = sign
    return changes

@lru_cache(None)
def gap(m, a, b):
    n = m + 2*a + 4*b
    f = characteristic(m, a, b)
    assert f.degree() == n and f.LC() == 1
    coeffs = [int(c)*S**j for j, c in enumerate(f.all_coeffs())]
    A = np.zeros((n, n))
    def edge(i, j):
        A[i, j] = A[j, i] = 1
    for i in range(1, m):
        edge(i-1, i)
    j = m
    for h in (0, m-1):
        for _ in range(a):
            edge(h, j)
            j += 1
        for _ in range(b):
            edge(h, j)
            edge(j, j+1)
            j += 2
    assert j == n
    intervals = []
    for rank, estimate in enumerate(np.linalg.eigvalsh(A)[-2:][::-1]):
        t = round(float(estimate)*S)
        pad = 3
        while not (count_gt(coeffs, t-pad) > rank >= count_gt(coeffs, t+pad)):
            pad *= 2
        intervals.append((t-pad, t+pad))
    (rl, ru), (sl, su) = intervals
    assert rl > su
    return rl-su, ru-sl

def outward(lo, hi, scale):
    return int(lo*scale//1), int(-(-hi*scale//1))

results = []
previous_k = None
for n in range(10, 41):
    comets = [(gap(n-2*k, k, 0), k) for k in range((n-2)//2+1)]
    (unused, cu), k = min(comets, key=lambda row: row[0][1])
    cl = min(interval[0] for interval, _ in comets)
    rows = []
    for b in range(2, (n-2)//4+1):
        for a in range((n-4*b-2)//2+1):
            m = n-4*b-2*a
            lo, hi = gap(m, a, b)
            rows.append((Fraction(lo, cu), Fraction(hi, cl), n, (m,a,b), k))
    results.extend(rows)
    winner = min(rows, key=lambda r: r[1])
    if previous_k != k or n in (10, 20, 21, 30, 40):
        print("n,k,nearest(m,a,b),min ratio enclosure /10000:", n, k, winner[3],
              outward(min(r[0] for r in rows), winner[1], 10000), flush=True)
    previous_k = k

print("tested:", len(results), "not strictly excluded:",
      [(r[2],r[3],r[4]) for r in results if r[0] <= 1])
for start, stop in ((10,20), (21,40)):
    rows = [r for r in results if start <= r[2] <= stop]
    w = min(rows, key=lambda r:r[1])
    lo, hi, n, obj, k = w
    runner = min(r[0] for r in rows if r != w)
    print("band:", (start,stop), "closest:", (n,obj,k),
          "ratio enclosure /100000:", outward(lo,hi,100000),
          "all other ratios lower bound /100000:", int(100000*runner//1))
    print("family and comparator gap enclosures /", S, ":",
          gap(*obj), gap(n-2*k,k,0))
    print("family chi:", characteristic(*obj).factor_list())
    print("comet chi:", characteristic(n-2*k,k,0).factor_list())
```
