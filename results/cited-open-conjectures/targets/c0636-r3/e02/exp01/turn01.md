```python
import time
from itertools import chain
import numpy as np

def divide(x, s):
    # In ascending blocks, x[t-s] already belongs to the quotient.
    for i in range(s, len(x), s):
        j = min(i+s, len(x))
        x[i:j] += x[i-s:j-s]

def advance(g, n):
    # G_n/G_{n-1}: 30 new numerator factors, 5+25 new denominator factors.
    olddeg = 125*(n-1)**2
    H = 125*n*n//2
    x = np.zeros(H+1, dtype=object)
    x[:len(g)] = g
    tail = g[::-1] if olddeg % 2 else g[:-1][::-1]
    z = min(len(tail), len(x)-len(g))
    x[len(g):len(g)+z] = tail[:z]
    for r in range(30*(n-1)+1, 30*n+1):
        for j in range(len(x), r, -16384):
            i = max(r, j-16384)
            x[i:j] -= x[i-r:j-r]
    for s in chain(range(5*(n-1)+1, 5*n+1), range(25*(n-1)+1, 25*n+1)):
        divide(x, s)
    return x

def verify(m, t):
    x = [1] + [0]*t
    for s in chain(range(1, m+1), (2*m-1, 3*m-1)):
        for i in range(s, t+1):
            x[i] += x[i-s]
    for r in chain((1, 1), range(5*m+1, 6*m+1)):
        for i in range(t, r-1, -1):
            x[i] -= x[i-r]
    return x[t]

def scan(g, n):
    m = 5*n
    a, b = 2*m-1, 3*m-1
    L, T = 10*m+3, (5*m*m-5*m+4)//2
    A, B, C = [0]*a, [0]*b, [0]*b
    prev = delta = 0
    best, args, pair = None, [], None
    aneg = bneg = both = zeros = 0
    for t, gt in enumerate(g[:T+1]):
        d = gt-prev
        e = d-delta
        prev, delta = gt, d
        i, j = t % a, t % b
        sa = A[i] = e+A[i]
        sb = B[j] = e+B[j]
        c = C[j] = sa+C[j]
        if t < L:
            continue
        aneg += sa < 0
        bneg += sb < 0
        if sa < 0 and sb < 0:
            both += 1
            print("simultaneous", (n,t,sa,sb,c), flush=True)
        if c < 0:
            v = verify(m, t)
            assert v == c
            print("verified negative (n,t,C)", (n,t,v), flush=True)
        w = max(sa, sb)
        zeros += w == 0
        if best is None or w < best:
            best, args, pair = w, [t], (sa,sb,c)
        elif w == best:
            args.append(t)
    return max(0,T-L+1), best, [t-L for t in args], pair, (aneg,bneg,both,zeros)

g = np.array([1], dtype=object)
start = time.monotonic()
rows = []
for n in range(1, 101):
    tick = time.monotonic()
    g = advance(g, n)
    row = scan(g, n)
    rows.append(row)
    if n <= 3 or n % 10 == 0:
        print("n,count,min,argmin_offsets,(Sa,Sb,C),sign_counts", n, *row, flush=True)
    elapsed = time.monotonic()-start
    if elapsed + 2*(time.monotonic()-tick) > 250:
        break
print("last n and row", n, rows[-1])
print("total degrees", sum(r[0] for r in rows))
print("total (Sa<0,Sb<0,both<0,max=0)", tuple(map(sum, zip(*(r[4] for r in rows)))))
print("exceptions to unique argmin at 50n+3", [(i,r[2]) for i,r in enumerate(rows,1) if r[2] != [0]])
print("elapsed", round(time.monotonic()-start,2))
```
