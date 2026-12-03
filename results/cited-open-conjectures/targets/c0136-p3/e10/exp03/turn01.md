```python
from fractions import Fraction
from functools import cache
from itertools import groupby, product
from math import comb, factorial, prod

@cache
def w(d):
    return prod(range(1, 2*d + 2, 2))

def norm(ds):
    return N(tuple(sorted(ds)))

@cache
def N(ds):
    # N = 24^g g! * prod((2d_i+1)!!) * <prod tau_{d_i}>_g.
    n = len(ds)
    g, rem = divmod(sum(ds) - n + 3, 3)
    assert rem == 0 and g >= 0 and 2*g - 2 + n > 0
    if g == 0:
        return factorial(n-3) * prod(map(w, ds)) // prod(map(factorial, ds))
    if n == 1:
        return w(ds[0])

    d, *tail = ds
    R = tuple(tail)
    if d == 1:
        return 3 * (2*g + n - 3) * N(R)

    # Labelled DVV merge sum; for d=0 this is the string equation.
    ans = 0
    for e, copies in groupby(R):
        m = sum(1 for _ in copies)
        if e:
            j = R.index(e)
            ans += m * (2*e+1) * norm(R[:j] + R[j+1:] + (d+e-1,))
    if d == 0:
        return ans

    for a in range((d-2)//2 + 1):
        b = d-2-a
        ans += 12*g * (1 if a == b else 2) * norm(R + (a,b))

    # Fix one labelled mark on the right, removing DVV's factor 1/2.
    groups = [(e, len(tuple(c))) for e, c in groupby(R[:-1])]
    for ks in product(*(range(m+1) for e, m in groups)):
        left = tuple(e for (e,m), k in zip(groups,ks) for _ in range(k))
        excess = sum(left) - len(left)
        for a in range((-excess-2) % 3, d-1, 3):
            h = (a + excess + 2)//3
            if not 0 < h < g:
                continue  # all original marks have degree >=2: no genus-zero side
            right = tuple(e for (e,m), k in zip(groups,ks)
                          for _ in range(m-k)) + (R[-1],)
            mult = prod(comb(m,k) for (e,m), k in zip(groups,ks))
            ans += (mult * comb(g,h) * norm(left + (a,))
                    * norm(right + (d-2-a,)))
    return ans

def scaled_residue(ds):
    assert min(ds) >= 2 and sum(ds) == 69 + len(ds)
    scale = 24**24 * factorial(24) * prod(map(w, ds))
    I = Fraction(norm(ds), scale)
    x = 13**4 * I
    assert x.denominator % 13, "Holmes ceiling violated"
    r = x.numerator * pow(x.denominator, -1, 13**2) % 13**2
    print("tuple:", ds, "\nintegral:", I,
          "\n13^4 I mod 169:", r, "\n13^4 I mod 13:", r % 13, flush=True)
    return r % 13

first = scaled_residue((6,6,6,6,50))
if first == 0:
    # Prioritize the core tuple singled out by the supplied separating sum.
    C = scaled_residue((6,6,6,6,25,26))
    A = scaled_residue((2,6,6,6,6,25,25))
    assert (A + C) % 13 == 3
```
