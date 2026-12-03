```python
from functools import cache
from fractions import Fraction
from itertools import groupby
from math import comb, factorial, prod

p, g = 13, 19
df = [1]
for d in range(1, 100):
    df.append(df[-1] * (2*d + 1))

def normalizer(h, D):
    return 24**h * factorial(h) * prod(df[e] for e in D)

def anchored_splits(R):
    # Fix one labelled mark on the left. Exchanging the two components
    # accounts exactly for the 1/2 in the ordered separating sum.
    groups = [(e, len(tuple(run))) for e, run in groupby(R[1:])]
    def visit(i, L, K, weight, mult):
        if i == len(groups):
            yield L, K, weight, mult
            return
        e, m = groups[i]
        for j in range(m + 1):
            yield from visit(i+1, L+(e,)*j, K+(e,)*(m-j),
                             weight+j*(e-1), mult*comb(m, j))
    yield from visit(0, (R[0],), (), R[0]-1, 1)

def lower(h, d, R, leading_only=False):
    s = 0
    for a in range((d-2)//2 + 1):
        b = d-2-a
        s += 12*h*(1 + (a != b))*N(h-1, (a, b)+R)
    for L, K, w, mult in anchored_splits(R):
        for a in range((-2-w) % 3, d-1, 3):
            b = d-2-a
            j = (a+2+w)//3
            if leading_only and j//6 + (h-j)//6 < 3:
                continue
            s += mult*comb(h, j)*N(j, (a,)+L)*N(h-j, (b,)+K)
    return s

@cache
def N(h, D):
    # Exactly 24^h h! prod_i (2D_i+1)!! times the labelled integral.
    if len(D) == 1:
        return df[D[0]]
    if h == 0:
        return (factorial(len(D)-3)*prod(df[e] for e in D)
                // prod(factorial(e) for e in D))
    d, R = D[0], D[1:]
    if d == 1:
        return 3*(2*h-3+len(D))*N(h, R)
    s = 0
    i = 0
    while i < len(R):
        e = R[i]
        j = i+1
        while j < len(R) and R[j] == e:
            j += 1
        if d+e >= 1:
            merged = tuple(sorted(R[:i]+(d+e-1,)+R[i+1:]))
            s += (j-i)*(2*e+1)*N(h, merged)
        i = j
    return s if d == 0 else s + lower(h, d, R)

def integral(h, D):
    return Fraction(N(h, D), normalizer(h, D))

def residue(num, den):
    x = Fraction(p**3*num, den)
    assert x.denominator % p != 0, ("ceiling exceeded", x)
    return x.numerator * pow(x.denominator, -1, p) % p

def tuples(total, n, least):
    if n == 1:
        if total >= least:
            yield (total+1,)
        return
    for k in range(least, total//n+1):
        for tail in tuples(total-k, n-1, k):
            yield (k+1,)+tail

def certificate(D, r):
    I = integral(g, D)
    assert sum(D) == 54+len(D) and min(D) >= 2
    assert residue(I.numerator, I.denominator) == r != 0
    assert I.denominator % p**3 == 0 and I.denominator % p**4 != 0
    print("WITNESS", D, "I =", I, "denominator / 13^3 =", I.denominator//p**3,
          "13^3 I mod 13 =", r, flush=True)

def run():
    assert integral(2, (2, 3)) == Fraction(29, 5760)
    assert integral(5, (2, 2, 4, 8)) == Fraction(27629, 33177600)
    count = 0
    found = False
    for n in range(1, 11):
        hist = [0]*p
        for D in tuples(54, n, 5):
            r = residue(N(g, D), normalizer(g, D))
            hist[r] += 1
            if r and not found:
                certificate(D, r)
                found = True
        count += sum(hist)
        print("all exponents >= 6; n =", n, "residue histogram =", hist, flush=True)
    if found:
        return
    for n in range(1, 55):
        zeros = 0
        for D in tuples(54, n, 1):
            if D[0] >= 6:
                continue
            # Every merge has fewer marks and hence zero scaled residue.
            r = residue(lower(g, D[0], D[1:], True), normalizer(g, D))
            if r:
                certificate(D, r)
                return
            zeros += 1
        count += zeros
        print("unit pivot; n =", n, "zero residues =", zeros, flush=True)
    assert count == 386155
    print("GLOBAL DEFICIT: all", count, "scaled residues vanish")

run()
```
