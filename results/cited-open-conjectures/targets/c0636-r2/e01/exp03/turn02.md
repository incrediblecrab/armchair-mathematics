```python
from itertools import accumulate
from math import isqrt
from operator import add, sub
from time import monotonic

started = monotonic()

def multiply(v, r, end):
    for hi in range(end, r, -8192):
        lo = max(r, hi - 8192)
        v[lo:hi] = map(sub, v[lo:hi], v[lo-r:hi-r])

def divide(v, d, end):
    if d < 128:
        for i in range(min(d, end)):
            v[i:end:d] = accumulate(v[i:end:d])
    else:
        for lo in range(d, end, d):
            hi = min(end, lo+d)
            v[lo:hi] = map(add, v[lo:hi], v[lo-d:hi-d])

def seed(m):
    w = 5*m
    end = w*m//2 + 1
    g = [1] + [0]*(end-1)
    for j in range(1, m+1):
        stop = min(end, w*j+1)
        multiply(g, w+j, stop)
        divide(g, j, stop)
    return g

def advance(g, m):
    # Recover the extra input coefficients by Gaussian reciprocity.
    D = 5*m*m
    C = 5*(m+5)**2//2
    g.extend(g[D-C:D-D//2][::-1])
    assert len(g) == C+1
    # Enlarge the rectangle by five rows, then by twenty-five columns.
    ds = (*range(m+1, m+6), *range(5*m+1, 5*m+26))
    for j, d in enumerate(ds, 1):
        multiply(g, 6*m+j, C+1)
        divide(g, d, C+1)

def scan(g, n):
    m = 5*n
    T = (5*m*m-5*m+4)//2
    v12 = 5*m*m*(6*m+1)
    lo = T-isqrt(9*v12//12)
    h = g[:T+1]
    divide(h, 2*m-1, T+1)
    divide(h, 3*m-1, T+1)

    def margin(t):
        d = 2*h[t-1]
        return h[t]+h[t-2]-d, d

    p0, d0 = margin(T)
    scale = 10**6 * 5*m**3
    profile = []
    for twice_x in (0, 1, 2, 4, 6):
        t = T-isqrt(twice_x**2*v12//48)
        p, d = margin(t)
        profile.append(scale*p//d)
    if n in (61, 80):
        assert profile[0] == {61: 1000191, 80: 1000146}[n]

    zero = lower = tied = 0
    for t in range(lo, T+1):
        p, d = margin(t)
        if p < 0:
            print("COUNTEREXAMPLE n,t,H[t],H[t-1],H[t-2],p:",
                  n, t, h[t], h[t-1], h[t-2], p, flush=True)
            raise SystemExit
        zero += p == 0
        if t < T:
            lhs, rhs = p*d0, p0*d
            lower += lhs < rhs
            tied += lhs == rhs
    return T-lo+1, zero, lower, tied, T, profile

g = seed(305)
counts = [0]*4
last_profile = None
strict_drop = True
for n in range(61, 101):
    if n > 61:
        advance(g, 5*(n-1))
    tested, zero, lower, tied, T, profile = scan(g, n)
    counts = list(map(add, counts, (tested, zero, lower, tied)))
    if last_profile is not None:
        strict_drop &= profile[0] < last_profile[0]
    last_profile = profile
    if n == 61 or n % 5 == 0:
        print("n,T,count,scaled profile floors:", n, T, tested, profile, flush=True)
    if monotonic()-started > 230:
        break
print("inclusive n range:", 61, n,
      "total tested, zero, below central relative margin, tied off center:", counts,
      "central scaled floors strictly decreasing:", strict_drop,
      "last T,profile:", T, last_profile, flush=True)
```
