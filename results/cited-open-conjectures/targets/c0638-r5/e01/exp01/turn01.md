```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, factorial, prod

@cache
def partitions(s, cap):
    if s == 0:
        return ((),)
    return tuple((j,) + tail
                 for j in range(min(s, cap), 0, -1)
                 for tail in partitions(s - j, j))

def dimension(shape):
    hooks = prod(width - j + sum(v > j for v in shape[i+1:])
                 for i, width in enumerate(shape) for j in range(width))
    f, rem = divmod(factorial(sum(shape)), hooks)
    assert rem == 0
    return f

@cache
def counts(n, h):
    r = n - h
    u = sum((-1)**(r-j) * comb(n, j)**2 * factorial(j)
            * comb(2*(n-j)-1, r-j) for j in range(r+1))
    e = n - 2*h - 2
    assert n < 3*h + 6
    correction = sum(dimension((h+1+a, h+1) + mu)**2
                     for a in range(e+1)
                     for mu in partitions(e-a, h+1))
    assert 0 < u - correction <= factorial(n)
    return u, u - correction

def gap(t):
    return t[1]**2 - t[0]*t[2]

def sign(x):
    return (x > 0) - (x < 0)

def decimal_bracket(x, places):
    scale = 10**places
    lo = x.numerator * scale // x.denominator
    return f"[{lo}/{scale}, {lo+1}/{scale})"

ratios = {}
cases = []
for k in range(25, 65):
    for d in range(-2, 9):
        n = 2*k + 2 + d
        if n <= 50:
            continue
        u, p = zip(*(counts(n, h) for h in (k-1, k, k+1)))
        before, after = gap(u), gap(p)
        ratios[k,d] = Fraction(p[1]**2, p[0]*p[2])
        cases.append((n, k, d, before, after))
        if after <= 0:
            print("NONPOSITIVE: n,k,d; P triple; signed gap:", n, k, d, p, after)

assert len(cases) == 439
print("sign counts (before, after, after-before):",
      sorted(Counter((sign(b), sign(a), sign(a-b)) for _,_,_,b,a in cases).items()))
print("gap change by d (decreased, unchanged, increased):",
      [(d, tuple(sum(sign(a-b) == s for _,_,dd,b,a in cases if dd == d)
                 for s in (-1,0,1))) for d in range(-2,9)])

k,d = min(ratios, key=ratios.get)
n = 2*k + 2 + d
print("minimum corrected ratio: n,k,d; exact enclosing interval:",
      n, k, d, decimal_bracket(ratios[k,d], 12))
print("ratio comparisons on incrementing k at fixed d:",
      dict(Counter(sign(v-ratios[k-1,d]) for (k,d),v in ratios.items() if (k-1,d) in ratios)))
print("ratio comparisons on incrementing d at fixed k:",
      dict(Counter(sign(v-ratios[k,d-1]) for (k,d),v in ratios.items() if (k,d-1) in ratios)))
print("smallest corrected integer gap (n,k,d,before,after):",
      min(cases, key=lambda row: row[4]))

if all(b > 0 for _,_,_,b,_ in cases):
    n,k,d,b,a = max(cases, key=lambda row: Fraction(abs(row[4]-row[3]), row[3]))
    x = Fraction(abs(a-b), b)
    if x:
        exponent = len(str(x.numerator)) - len(str(x.denominator))
        if x < Fraction(10)**exponent:
            exponent -= 1
        print("largest absolute relative gap change: n,k,d; mantissa interval; power of ten:",
              n,k,d, decimal_bracket(x / Fraction(10)**exponent, 6), exponent)

u,p = zip(*(counts(52,h) for h in (24,25,26)))
corrections = tuple(v-w for v,w in zip(u,p))
shapes = [(27,25), (26,25,1), (25,25,2), (25,25,1,1)]
assert corrections == (sum(dimension(s)**2 for s in shapes),
                       (comb(52,26)//27)**2, 0)
# Independent direct RSK sum at onset, with no coefficient extraction or subtraction.
direct = tuple(sum(dimension((h,)+tail)**2 for tail in partitions(52-h,h))
               for h in (24,25,26))
assert direct == p
print("onset (52,25): corrections; direct P triple; before and after gaps:",
      corrections, direct, gap(u), gap(p))
```
