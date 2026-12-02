```python
from fractions import Fraction as F
from math import comb, isqrt

S = 10**40

def gap(d, k, r):
    h, t = 2**d, k-r
    a, b, c = k-1, k-1+h, t+d
    edges = [(t*(t-1), b, b), (r*(r-1), a, a), (2*t*r, a, b),
             (2*t*(h-1), b, c), (2*t, b, c+1), (2*d, c, c+1),
             (d*(h-2), c, c), (1, c+1, c+1)]
    lo = hi = 0
    for m, i, j in edges:
        p = isqrt(S*S // (i*j))
        lo += m*p
        hi += m*(p + (p*p*i*j != S*S))

    # Nonnegative quotient of B-P+I. Its Perron root is lambda_2+1.
    Q = [[0]*(d+3) for _ in range(d+3)]
    Q[0][:2] = [t, r]
    Q[1][:2] = [t, r]
    for i in range(d+1):
        u = 2+i
        Q[0][u], Q[u][0] = comb(d, i), t
        Q[u][u] = int(i != 0)
        if i:
            Q[u][u-1] = i
        if i < d:
            Q[u][u+1] = d-i
    if r == 0:
        del Q[1]
        for row in Q:
            del row[1]

    # Every positive integer vector gives rigorous lower and upper
    # Perron bounds; no polynomial root isolation is needed.
    v = [1]*len(Q)
    for step in range(512):
        w = [sum(x*y for x, y in zip(row, v)) for row in Q]
        if step % 4 == 0:
            ratios = [F(x, y) for x, y in zip(w, v)]
            L, U = min(ratios), max(ratios)
            if U-L < F(1, 10**20):
                return F(lo, S)-U, F(hi, S)-L
        v = w
    raise ArithmeticError((d, k, r, U-L))

def outward(I, den):
    L, U = I
    return (L*den).__floor__(), (U*den).__ceil__(), den

cases = {}
for d in range(2, 7):
    for k in (3, 10, 80, 1000, 10**6):
        for r in sorted({0, 1, 2, k//2, k-1}):
            cases[d, k, r] = gap(d, k, r)

best = min(cases, key=lambda x: cases[x][1])
print("certified positive / tested:", sum(L > 0 for L, U in cases.values()), len(cases))
print("least (d,k,k-t), gap enclosure:", best, outward(cases[best], 10**12))
print("least separated:", all(cases[best][1] < L for x, (L, U) in cases.items() if x != best))
for d, r in [(2, 0), (2, 1), (2, 2), (3, 0), (4, 0)]:
    k = 10**6
    print("(d,k,k-t), enclosure of (k+2^d)*gap:",
          (d, k, r), outward(tuple((k+2**d)*v for v in cases[d, k, r]), 10**6))
```
