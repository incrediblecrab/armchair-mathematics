```python
from fractions import Fraction
from functools import lru_cache
from itertools import groupby
from math import comb, factorial, prod

odd = [1]  # odd[e] = (2e+1)!!
for e in range(1, 80):
    odd.append((2*e + 1) * odd[-1])

@lru_cache(maxsize=2048)
def splits(t):
    # Fix one labeled mark on the left to absorb DVV's separating factor 1/2.
    rows = [((t[0],), (), 2 + t[0] - 1, 1)]
    for e, run in groupby(t[1:]):
        c = sum(1 for _ in run)
        rows = [(L + (e,)*i, R + (e,)*(c-i), w + i*(e-1), u*comb(c,i))
                for L, R, w, u in rows for i in range(c+1)]
    return rows

@lru_cache(maxsize=350000)
def B(ds):
    # Integer-normalized labeled integral: 24^g g! prod_i (2d_i+1)!! I.
    n = len(ds)
    g, rem = divmod(sum(ds) - n + 3, 3)
    assert rem == 0 and g >= 0 and 2*g - 2 + n > 0
    k, t = ds[0], ds[1:]
    if n == 1:
        return odd[k]
    if g == 0:
        return factorial(n-3)*prod(odd[e] for e in ds)//prod(factorial(e) for e in ds)
    if k == 1:
        return 3*(2*g+n-3)*B(t)

    total = 0
    for i, e in enumerate(t):
        if (i and t[i-1] == e) or k+e == 0:
            continue
        merged = tuple(sorted(t[:i] + t[i+1:] + (k+e-1,)))
        total += t.count(e)*(2*e+1)*B(merged)
    if k == 0:
        return total

    for a in range((k-2)//2 + 1):
        b = k-2-a
        total += 12*g*(1 if a == b else 2)*B((a,b) + t)
    for L, R, w, mult in splits(t):
        for a in range((-w) % 3, k-1, 3):
            h = (a+w)//3
            b = k-2-a
            total += mult*comb(g,h)*B((a,) + L)*B((b,) + R)
    return total

def integral(ds):
    g = (sum(ds)-len(ds)+3)//3
    return Fraction(B(ds), 24**g * factorial(g) * prod(odd[e] for e in ds))

def vp(x, p):
    assert x > 0
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v

assert integral((2,3)) == Fraction(29,5760)
assert integral((2,2,2)) == Fraction(7,240)

for p, m in [(5,5), (5,6), (7,7)]:
    s = (p-1)//2
    g, d = 1+m*s, 3*s+1
    assert 2*g//(p-1) == m
    for j in range(m//2+1):
        ds = (d-p,)*j + (d,)*(m-2*j) + (d+p,)*j
        assert min(ds) >= 2 and sum(ds) == 3*g-3+len(ds)
        I = integral(ds)
        scaled = p**(m+1)*I
        residue = (scaled.numerator * pow(scaled.denominator, -1, p)) % p
        print(f"p={p} m={m} g={g} j={j} ds={ds} I={I} "
              f"v_den={vp(I.denominator,p)} residue={residue}", flush=True)
```
