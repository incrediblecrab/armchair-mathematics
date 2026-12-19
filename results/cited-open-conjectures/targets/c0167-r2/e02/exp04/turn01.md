```python
from math import isqrt

S = 10**12

def randic_bounds(k, a, h, ell, r):
    # Direct edge count over both halves and the cut.
    u = k - a
    d0, d1, d2 = k - 1, k - 1 + h, a + ell + r
    terms = [(u*(u-1), d0*d0), (2*u*a, d0*d1),
             (a*(a-1), d1*d1), (2*a*h, d1*d2), (h*(ell+r), d2*d2)]
    lo = hi = 0
    for m, d in terms:
        z = (S*m)**2
        q = isqrt(z // d)
        lo += q
        hi += q + (q*q*d != z)
    return lo, hi

def poly(y, k, a, h, ell, r):
    # Exactly S^3 P(y/S).
    return y*(y-k*S)*(y-(1+ell-r)*S) - a*h*(y-(k-a)*S)*S*S

def margin_bounds(k, a, h, ell, r):
    lo, hi = k*S, (k+h)*S
    while hi-lo > 1:
        mid = (lo+hi)//2
        if poly(mid, k, a, h, ell, r) < 0:
            lo = mid
        else:
            hi = mid
    L, U = randic_bounds(k, a, h, ell, r)
    return L-hi, U-lo

def cases():
    for k in range(2, 25):
        for a in range(1, k):
            for h in range(1, k+1):
                yield k, a, h, 0, 1
                if h > 1:
                    for r in range(1, h+1):
                        yield k, a, h, h-1, r
            for h in range(k+1, 2*k+1):
                yield k, a, h, h-1, h

n = certified = comparison = 0
unresolved = []
for k, a, h, ell, r in cases():
    args = k, a, h, ell, r
    L, U = randic_bounds(*args)
    n += 1
    if L > k*S and poly(L, *args) > 0:
        certified += 1
    elif len(unresolved) < 5:
        unresolved.append((args, margin_bounds(*args)))

    # Auxiliary disjoint halves: replace each port graph by a mu-regular
    # circulant and remove the cut. Its shifted port diagonal dominates
    # the odd block's, since mu >= ell-r.
    mu = 2*((ell-r+1)//2)
    assert 0 <= mu <= ell and mu >= ell-r
    _, split_upper = randic_bounds(k, a, h, mu, 0)
    comparison += L > split_upper

print("finite grid:", n, "strict positive margins:", certified,
      "strict R > 2R(auxiliary half):", comparison, "unresolved:", unresolved)
print("fixed h=4, k=t^3, a=t; rigorous intervals for 10^12*(R-lambda2-1)")
for t in (10, 100, 1000, 10000):
    for ell, r in ((3, 4), (3, 2), (3, 1), (0, 1)):
        print((t, ell, r), margin_bounds(t**3, t, 4, ell, r))
```
