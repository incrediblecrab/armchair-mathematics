```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, lcm, prod

@cache
def df(k):
    return prod(range(k, 0, -2))

def canon(ds):
    return tuple(sorted(ds))

@cache
def psi(ds):
    n = len(ds)
    g, rem = divmod(sum(ds) - n + 3, 3)
    if not n or rem or g < 0 or 2*g - 2 + n <= 0:
        return Fraction(0)
    if g == 0:
        return Fraction(factorial(n-3), prod(factorial(i) for i in ds))
    if n == 1:
        return Fraction(1, 24**g * factorial(g))

    d, tail = ds[0], ds[1:]
    if d == 1:
        return (2*g - 2 + len(tail)) * psi(tail)

    total = Fraction(0)
    groups = tuple(Counter(tail).items())
    for b, m in groups:
        if b+d == 0:
            continue
        i = tail.index(b)
        merged = canon(tail[:i] + tail[i+1:] + (b+d-1,))
        total += m * (df(2*(b+d)-1) // df(2*b-1)) * psi(merged)
    if d == 0:
        return total

    # Ordinary (unscaled) DVV, including every labelled separating split.
    boundary = Fraction(0)
    for a in range(d-1):
        b = d-2-a
        boundary += df(2*a+1)*df(2*b+1)*psi(canon((a,b)+tail))
    for counts in product(*(range(m+1) for _,m in groups)):
        left = tuple(x for (x,m),k in zip(groups,counts) for _ in range(k))
        right = tuple(x for (x,m),k in zip(groups,counts) for _ in range(m-k))
        mult = prod(comb(m,k) for (_,m),k in zip(groups,counts))
        for a in range(d-1):
            h, rem = divmod(sum(left)+a-len(left)+2, 3)
            if rem or not 0 <= h <= g:
                continue
            b = d-2-a
            boundary += (mult * df(2*a+1) * df(2*b+1)
                         * psi(canon((a,)+left)) * psi(canon((b,)+right)))
    return (total + boundary/2) / df(2*d+1)

def partitions(n, least=1):
    if n == 0:
        yield ()
    for k in range(least, n+1):
        for tail in partitions(n-k,k):
            yield (k,)+tail

def v5(n):
    k = 0
    while n % 5 == 0:
        k += 1
        n //= 5
    return k

# At q=p=5 the Hodge upper bound first allows exponent 6.
# Check the proposed witness against the defining LCM for both remainders.
for g in (10,11):
    q,r = divmod(g,2)
    witness = (2,)*q + (5*q+3*r-2,)
    D = 1
    histogram = Counter()
    for part in partitions(3*g-3):
        ds = tuple(k+1 for k in part)  # sum(d_i-1)=3g-3, d_i>=2
        value = psi(ds)
        D = lcm(D,value.denominator)
        histogram[v5(value.denominator)] += 1
    I = psi(witness)
    Z = 5**q * I
    residue = (Z.numerator * pow(Z.denominator,-1,5) % 5
               if Z.denominator % 5 else None)
    print("g, number of tuples, D_g, v5(D_g):",
          g, sum(histogram.values()), D, v5(D), flush=True)
    print("denominator-exponent histogram:", sorted(histogram.items()))
    print("witness, I, v5(denom(I)), scaled residue:",
          witness, I, v5(I.denominator), residue, flush=True)
```
