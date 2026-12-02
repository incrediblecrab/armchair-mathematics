```python
from math import comb, prod
from functools import lru_cache
from importlib.util import find_spec

@lru_cache(None)
def balanced_f(n, k):
    h, r = divmod(n, k)
    rows = [h + (i < r) for i in range(k)]
    ell = [x + k - 1 - i for i, x in enumerate(rows)]
    left, mult = n, 1
    for x in rows[:-1]:
        mult *= comb(left, x)
        left -= x
    vand = prod(ell[i] - ell[j] for j in range(k) for i in range(j))
    den = prod(prod(range(x + 1, y + 1)) for x, y in zip(rows, ell))
    f, rem = divmod(mult * vand, den)
    assert rem == 0
    return f

def bound(n, k):
    return (k*k - 1)**(2*n), balanced_f(n, k)**4

def protected(n, k):
    a, b = bound(n, k)
    return 8*a <= 3*b

def D(h, r):
    n = 8*h + r
    return (prod(n+j for j in range(1, 9))**2
            - 63**8 * prod(h + (i < r) + 8-i for i in range(8))**2)

print("r, anchor n, floor(10^6 B) at n-8 and n, positive Newton coefficients")
for r in range(8):
    lo = (1281-r+7)//8
    assert not protected(8*lo+r, 8)
    hi = 2*lo
    while not protected(8*hi+r, 8):
        hi *= 2
    while hi-lo > 1:
        mid = (hi+lo)//2
        if protected(8*mid+r, 8):
            hi = mid
        else:
            lo = mid
    n = 8*hi+r
    ds = [D(hi+i, r) for i in range(17)]
    newton = []
    while ds:
        newton.append(ds[0])
        ds = [v-u for u, v in zip(ds, ds[1:])]
    assert min(newton) > 0
    floors = [10**6*a//b for a,b in (bound(n-8,8), bound(n,8))]
    print(r, n, *floors, len(newton), flush=True)

n = 8**6
for k in range(9, 40):
    a, b = bound(n, k)
    print("moving m=8, k, protected, numerator-minus-denominator bit lengths:",
          k, 8*a <= 3*b, (8*a).bit_length() - (3*b).bit_length(), flush=True)
    if 8*a > 3*b:
        break
print("arithmetic backends:", {s: bool(find_spec(s)) for s in ("flint", "gmpy2")})
```
