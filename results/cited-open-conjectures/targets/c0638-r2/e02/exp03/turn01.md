```python
from math import comb, factorial, isqrt
from fractions import Fraction

def u(n, j):
    # Coefficient of v^(n-j) in the defining polynomial for U, indexed by a=n-s.
    term = comb(n, j)**2 * factorial(n-j)
    total = term
    for a in range(j, n):
        num = term * (n-a) * (2*a) * (2*a+1)
        den = (a+1)**2 * (a-j+1) * (a+j)
        term, rem = divmod(-num, den)
        assert rem == 0
        total += term
    assert total > 0
    return total

def T(n, j):
    b = j+1
    d = n-2*b
    if d < 0:
        return 0, 1
    h = (j+2)**2
    assert d < h
    base = (comb(n, b)*comb(n-b, b))**2 * factorial(d)
    return base*h*h, (h-d)**2

def floor_ratio(pair, scale):
    x, y = pair
    return scale*x//y

def scaled_log_bounds(m, lo, hi):
    # Round the ratio bounds outward before using the exact atanh series.
    scale = 10**16
    L = Fraction(floor_ratio(lo, scale), scale)
    H = Fraction(-(-scale*hi[0]//hi[1]), scale)
    assert 1 <= L <= H
    def series(x):
        z = (x-1)/(x+1)
        s = 2*m*sum(z**i/i for i in range(1, 24, 2))
        tail = 2*m*z**25/(25*(1-z*z))
        return s, s+tail
    a, b = series(L)[0], series(H)[1]
    return (10**9*a.numerator//a.denominator,
            -(-10**9*b.numerator//b.denominator))

def sci_bracket(x, y):
    if not x:
        return "zero"
    s = 0
    while x < 10**6*y:
        x *= 10
        s += 1
    q = x//y
    return f"[{q},{q+1})/10^{s}"

worst = None
weakest = None
failed = []
passed = 0
selected = {5, 8, 9, 10, 12, 16, 24, 32, 48, 64}
for m in range(5, 65):
    n = m*m
    k = isqrt(15*n)+1
    assert (k-1)**2 < 15*n < k*k and 1 < k < n
    left, center, right = U = [u(n, j) for j in (k-1, k, k+1)]
    bounds = [T(n, j) for j in (k-1, k, k+1)]
    (tl, dl), (tc, dc), (tr, dr) = bounds
    product = left*right
    v = center*dc-tc
    lo = (v*v, dc*dc*product)
    if v <= 0 or lo[0] <= lo[1]:
        failed.append((m,n,k))
        continue
    passed += 1
    assert left*dl > tl and right*dr > tr
    hi = (center**2*dl*dr, (left*dl-tl)*(right*dr-tr))
    # Fraction of the positive surrogate minor consumed by the center bound.
    x = tc*(2*center*dc-tc)
    y = dc**2*(center**2-product)
    if worst is None or x*worst[1] > worst[0]*y:
        worst = (x,y,m,k,tc,dc,center)
    if weakest is None or lo[0]*weakest[1] < weakest[0]*lo[1]:
        weakest = (*lo,m,k)
    if m in selected:
        print("m,n,k", (m,n,k), "floor(1e12 Rlo), ceil(1e12 Rhi)",
              floor_ratio(lo,10**12), -(-10**12*hi[0]//hi[1]),
              "bounds for 1e9*m*C_P", scaled_log_bounds(m,lo,hi))
    if m == 8:
        print("first center correction bound: u triple, T numerator/denominator", U, (tc,dc))

print("strictly certified", passed, "inconclusive parameters", failed)
if worst:
    x,y,m,k,t,d,c = worst
    print("largest fraction of surrogate minor consumed: m,k",m,k,sci_bracket(x,y),
          "T/u bracket",sci_bracket(t,d*c))
if weakest:
    a,b,m,k = weakest
    print("smallest certified ratio lower bound: m,k",m,k,
          "floor(1e15 Rlo)",10**15*a//b)
```
