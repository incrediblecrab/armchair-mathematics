```python
from math import comb, factorial
from fractions import Fraction
from itertools import permutations
from importlib.util import find_spec
from ctypes.util import find_library

def crossings(n):
    events = []
    a, b = 1, n - 1
    for r in range(2, n):
        a, b = b, (n-r)*b - (r-1)*a
        k = n-r
        if b == 0:
            events.append((k-1, k, k+1))
        elif a*b < 0:
            events.append((k, k+1))
        if len(events) == 2:
            return events
    return events

def occupation(n, k):
    # Sum J_l(2 sqrt(z))^2 over l >= k before extracting [z^n]e^z.
    # The alternating partial binomial sum gives binom(2q-1,q-k).
    term = factorial(n-k) * comb(n,k)**2
    total = term
    for q in range(k, n):
        term = -(term * (n-q)*(2*q)*(2*q+1) //
                 ((q+1)**2*(q-k+1)*(q+k)))
        total += term
    assert 0 < total <= factorial(n)
    return total

# Independent check of the coefficient and the k-1 particle offset.
from bisect import bisect_left
for n in range(1,8):
    counts = [0]*(n+1)
    for w in permutations(range(n)):
        rows = []
        for x in w:
            for row in rows:
                i = bisect_left(row, x)
                if i == len(row):
                    row.append(x)
                    break
                row[i], x = x, row[i]
            else:
                rows.append([x])
        for i, row in enumerate(rows):
            j = len(row)-i
            if j >= 1:
                counts[j] += 1
    assert counts[1:] == [occupation(n,k) for k in range(1,n+1)]

squares = {m*m for m in range(23,41)}
shifted = {m*m+d for m in range(23,33) for d in (-1,1)}
quartic = {m**4:m for m in range(5,9)}
selected = []
print("optional arithmetic backends:",
      {p:bool(find_spec(p)) for p in ("flint","gmpy2","numba")},
      {p:find_library(p) for p in ("flint","gmp","gmpxx")}, flush=True)
for n in sorted(squares | shifted | quartic.keys()):
    events = crossings(n)
    edge = set().union(*events)
    band = set()
    if n in quartic:
        m = quartic[n]
        band = set(range(2*m*m-3*m,2*m*m-m+1))
    ks = edge | band
    A = {j:occupation(n,j) for k in ks for j in (k-1,k,k+1)
         if j not in ()} if False else {
        j:occupation(n,j) for j in sorted({k+d for k in ks for d in (-1,0,1)})}
    R = {k:Fraction(A[k]**2,A[k-1]*A[k+1]) for k in ks}
    keep = edge.copy()
    bandmin = None
    if band:
        bandmin = min(sorted(band),key=R.get)
        keep.update(k for k in band if R[k] == R[bandmin])
    selected.extend((R[k],n,k) for k in keep)
    print(n, "crossings", events, "bandmin", bandmin,
          "selected (k, floor(10^12*(R(A)-1)))",
          [(k,(R[k]-1)*10**12//1) for k in sorted(keep)], flush=True)
print("selected",len(selected),"occupation dips",sum(r<1 for r,n,k in selected))
print("lowest occupation ratios (n,k,floor(10^18*(R(A)-1))):",
      [(n,k,(r-1)*10**18//1) for r,n,k in sorted(selected)[:10]])
```
