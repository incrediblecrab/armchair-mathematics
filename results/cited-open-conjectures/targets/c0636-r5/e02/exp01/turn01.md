```python
from itertools import accumulate
from operator import add, sub
from math import comb
from time import monotonic

def multiply_factor(x, d):
    for hi in range(len(x), d, -8192):
        lo = max(d, hi - 8192)
        x[lo:hi] = map(sub, x[lo:hi], x[lo-d:hi-d])

def divide_factor(x, d):
    L = len(x)
    if d >= L:
        return
    if d < 64:
        for r in range(d):
            x[r::d] = accumulate(x[r::d])
    else:
        for lo in range(d, L, d):
            hi = min(lo + d, L)
            x[lo:hi] = map(add, x[lo:hi], x[lo-d:hi-d])

def grow(g, degree, num, den):
    # The next Gaussian polynomial is the old one times (1-q^num)/(1-q^den).
    new_degree = degree + num - den
    end = new_degree // 2
    g.extend(g[degree-t] for t in range(len(g), min(end, degree) + 1))
    g.extend([0] * (end + 1 - len(g)))
    multiply_factor(g, num)
    divide_factor(g, den)
    return new_degree

def direct(m, T):
    x = [1, -2, 1][:T+1] + [0] * max(0, T-2)
    for d in (*range(1, m+1), 2*m-1, 3*m-1):
        for t in range(d, T+1):
            x[t] += x[t-d]
    for d in range(5*m+1, 6*m+1):
        for t in range(T, d-1, -1):
            x[t] -= x[t-d]
    return x

def inspect(n, g):
    m = 5*n
    a, b = 2*m-1, 3*m-1
    T = (5*m*m-5*m+4)//2
    assert 2*sum(g) - (g[-1] if m%2 == 0 else 0) == comb(6*m, m)
    h = g[:T+1]
    multiply_factor(h, 1)
    multiply_factor(h, 1)
    divide_factor(h, a)
    C = h.copy()
    divide_factor(C, b)

    hb = [t for t, v in enumerate(h) if t != 1 and v < 0]
    cb = [t for t, v in enumerate(C) if t != 1 and v < 0]
    hz = [t for t, v in enumerate(h) if v == 0]
    cz = [t for t, v in enumerate(C) if v == 0]
    print("n,T =", n,T, "h(1),C(1) =", h[1],C[1],
          "unexpected negatives h,C =", len(hb),len(cb),
          "zero counts and first 8 locations h,C =", (len(hz),hz[:8]),(len(cz),cz[:8]),
          "h(b+1) =", h[b+1],
          "floor(10^9 h(T)/C(T)) =", 10**9*h[T]//C[T] if C[T] else None,
          flush=True)
    if hb:
        t = hb[0]
        print("first stronger-condition failure (n,t,h,C) =", (n,t,h[t],C[t]), flush=True)
    if cb or C[1] != -1:
        suspect = cb + ([1] if C[1] != -1 else [])
        x = direct(m, max(suspect))
        assert all(x[t] == C[t] for t in suspect)
        print("directly verified (n,t,C) =", (n,suspect[0],x[suspect[0]]), flush=True)
        return False
    return True

start = monotonic()
m = 310
w = 5*m
g, degree = [1], 0
for r in range(1, m+1):
    degree = grow(g, degree, w+r, r)

for n in range(62, 81):
    assert (m,w,degree) == (5*n,25*n,125*n*n)
    if not inspect(n, g) or n == 80 or monotonic()-start > 235:
        break
    # Increase the rectangle by five rows and twenty-five columns.
    for _ in range(5):
        m += 1
        degree = grow(g, degree, w+m, m)
    for _ in range(25):
        w += 1
        degree = grow(g, degree, w+m, w)
print("last complete n =", n, "elapsed seconds =", round(monotonic()-start, 2))
```
