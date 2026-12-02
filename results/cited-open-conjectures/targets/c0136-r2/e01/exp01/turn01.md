```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod

@cache
def df(k):
    return prod(range(k, 0, -2))

def canon(ds):
    return tuple(sorted(ds))

@cache
def W(ds):
    # W = 24^g g! * product((2d_i+1)!!) * <product tau_{d_i}>_g.
    n = len(ds)
    g, rem = divmod(sum(ds) - n + 3, 3)
    if not n or rem or g < 0 or 2*g - 2 + n <= 0:
        return 0
    if g == 0:
        return (factorial(n-3) * prod(df(2*d+1) for d in ds)
                // prod(factorial(d) for d in ds))
    if n == 1:
        return df(2*ds[0]+1)  # Equation (16).

    d, tail = ds[0], ds[1:]
    if d == 1:
        return 3 * (2*g - 2 + len(tail)) * W(tail)

    total = 0
    for b, mult in Counter(tail).items():
        if d == 0 and b == 0:
            continue
        i = tail.index(b)
        merged = canon(tail[:i] + tail[i+1:] + (b+d-1,))
        total += mult * (2*b+1) * W(merged)
    if d == 0:
        return total  # String equation in the W normalization.

    # Nonseparating term in DVV.
    for a in range(d-1):
        total += 12*g * W(canon((a, d-2-a) + tail))

    # In the separating term, fix one labelled mark on the right.
    # Exchanging the two components accounts for the usual factor 1/2.
    fixed = tail[-1]
    groups = tuple(Counter(tail[:-1]).items())
    for counts in product(*(range(m+1) for _, m in groups)):
        left = tuple(x for (x, m), k in zip(groups, counts) for _ in range(k))
        right = tuple(x for (x, m), k in zip(groups, counts) for _ in range(m-k)) + (fixed,)
        mult = prod(comb(m,k) for (_,m), k in zip(groups, counts))
        for a in range(d-1):
            h, rem = divmod(sum(left) + a - len(left) + 2, 3)
            if rem or not 0 <= h <= g:
                continue
            u = W(canon((a,) + left))
            if u:
                total += mult * comb(g,h) * u * W(canon((d-2-a,) + right))
    return total

def integral(g, ds):
    ds = canon(ds)
    assert sum(ds) == 3*g-3+len(ds)
    return Fraction(W(ds), 24**g * factorial(g) * prod(df(2*d+1) for d in ds))

assert integral(2, (2,3)) == Fraction(29,5760)

for p, qmax in [(5,12), (7,8), (11,4), (13,3), (17,2), (19,2)]:
    s = (p-1)//2
    tested = 0
    errors = 0
    for q in range(qmax+1):
        residues = []
        for r in range(s):
            g = s*q+r
            if g < 2:
                continue
            d = p*q+3*r-2
            ds = (s,)*q + (d,)
            assert min(ds) >= 2
            I = integral(g, ds)
            Z = p**q * I
            actual = (Z.numerator * pow(Z.denominator, -1, p) % p
                      if Z.denominator % p else None)
            expected = pow(df(p-2)**q * 24**r * factorial(r), -1, p)
            tested += 1
            residues.append((r, actual))
            if actual != expected:
                errors += 1
                print("MISMATCH", p, g, ds, I, actual, expected, flush=True)
            if (p,g) in {(5,2), (5,10), (5,11), (7,21), (11,10)}:
                print("certificate p,g,q,r,d,I,residue:",
                      p, g, q, r, d, I, actual, flush=True)
        if q in (p, qmax):
            print("residues p,q,(r,scaled I mod p):", p, q, residues, flush=True)
    print("summary p,qmax,tested,mismatches:", p, qmax, tested, errors, flush=True)
```
