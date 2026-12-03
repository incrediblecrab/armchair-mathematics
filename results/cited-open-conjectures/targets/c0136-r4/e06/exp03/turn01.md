```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, isqrt, prod

@cache
def odd(d):
    return prod(range(1, 2*d + 2, 2))  # (2d+1)!!

def insert(ds, *extra):
    return tuple(sorted(ds + extra))

@cache
def C(g, ds):
    # 24^g g! prod_i (2d_i+1)!! times the labeled integral.
    n = len(ds)
    assert 2*g - 2 + n > 0 and sum(ds) == 3*g - 3 + n
    if g == 0:
        return (factorial(n-3) // prod(factorial(d) for d in ds)
                * prod(odd(d) for d in ds))
    if n == 1:
        return odd(ds[0])
    k, rest = ds[0], ds[1:]
    if k == 1:
        return 3 * (2*g + n - 3) * C(g, rest)

    groups = tuple(Counter(rest).items())
    join = 0
    for d, m in groups:
        if k + d >= 1:
            i = rest.index(d)
            join += m*(2*d+1)*C(g, insert(rest[:i]+rest[i+1:], k+d-1))
    if k == 0:
        return join

    handle = sum(C(g-1, insert(rest, a, k-2-a)) for a in range(k-1))
    separate = 0
    for js in product(*(range(m+1) for d, m in groups)):
        left = tuple(d for (d, m), j in zip(groups, js) for _ in range(j))
        right = tuple(d for (d, m), j in zip(groups, js) for _ in range(m-j))
        ways = prod(comb(m, j) for (d, m), j in zip(groups, js))
        offset = sum(left) - len(left) + 2
        for a in range((-offset) % 3, k-1, 3):
            h = (offset + a) // 3
            if not (0 <= h <= g):
                continue
            if 2*h-1+len(left) <= 0 or 2*(g-h)-1+len(right) <= 0:
                continue
            separate += (ways * comb(g, h) * C(h, insert(left, a))
                         * C(g-h, insert(right, k-2-a)))
    assert separate % 2 == 0
    return join + 12*g*handle + separate//2

def minkowski(m):
    T = 1
    for p in range(2, m+2):
        if all(p % j for j in range(2, isqrt(p)+1)):
            d = p-1
            while d <= m:
                T *= p**(m//d)
                d *= p
    return T

def vp(x, p):
    assert x > 0
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v

for p, q in [(5, 6), (5, 5), (5, 7), (5, 8)]:
    s = (p-1)//2
    g, b = s*q, s*(q-2)-2
    ds = tuple(sorted((p,)*(q+1) + (b,)))
    assert min(ds) >= 2 and sum(ds) == 3*g-3+len(ds)
    I = Fraction(C(g, ds), 24**g * factorial(g) * prod(odd(d) for d in ds))
    N = minkowski(2*g)*I
    assert N.denominator == 1
    w = vp(N.numerator, p)
    print(f"p={p} q={q} g={g} b={b} labeled_I={I}", flush=True)
    print(f"denom_exponent={vp(I.denominator,p)} predicted={q} "
          f"v_p(T*I)={w} excess_iff_below={vp(factorial(q),p)} "
          f"(T*I)/p^v_mod_p={(N.numerator//p**w)%p}", flush=True)
```
