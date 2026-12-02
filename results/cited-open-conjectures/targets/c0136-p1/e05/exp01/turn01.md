```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import groupby, product
from math import comb, factorial, prod
import ctypes.util, shutil

@cache
def df(d):
    return prod(range(1, 2*d+2, 2))

@cache
def N(t):
    n = len(t)
    w = sum(t) - n + 3
    if not n or w < 0 or w % 3:
        return 0
    g = w // 3
    if 2*g-2+n <= 0:
        return 0
    if g == 0:
        return factorial(n-3)*prod(map(df,t)) // prod(map(factorial,t))
    if n == 1:
        return df(t[0])
    d, rest = t[0], t[1:]
    if d == 1:
        return 3*(2*g+n-3)*N(rest)
    groups = tuple(Counter(rest).items())
    twice = 0
    for b, m in groups:
        if b+d >= 1:
            child = list(rest)
            child.remove(b)
            child.append(b+d-1)
            twice += 2*m*(2*b+1)*N(tuple(sorted(child)))
    for r in range(d-1):
        s = d-2-r
        twice += 24*g*N(tuple(sorted((r,s)+rest)))
        for k in product(*(range(m+1) for _,m in groups)):
            w1 = r+2+sum(i*(b-1) for i,(b,m) in zip(k,groups))
            if w1 % 3 or not 0 <= w1 <= 3*g:
                continue
            left = (r,) + tuple(b for i,(b,m) in zip(k,groups) for _ in range(i))
            right = (s,) + tuple(b for i,(b,m) in zip(k,groups) for _ in range(m-i))
            ways = prod(comb(m,i) for i,(b,m) in zip(k,groups))
            twice += ways*comb(g,w1//3)*N(tuple(sorted(left)))*N(tuple(sorted(right)))
    assert twice % 2 == 0
    return twice//2

def integral(t):
    t = tuple(sorted(t))
    g = (sum(t)-len(t)+3)//3
    return Fraction(N(t), 24**g*factorial(g)*prod(map(df,t)))

def vp(x,p):
    assert x
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e

assert integral((2,2,2)) == Fraction(7,240)
for p,t in [(5,(2,)*11+(56,)), (7,(3,)*7+(53,))]:
    x = integral(t)
    e = vp(x.denominator,p)-vp(x.numerator,p)
    u = x*p**e
    print("witness", p, t, x, "exponent", e,
          "unit", u.numerator*pow(u.denominator,-1,p)%p, flush=True)

a = [1]+[0]*66
for j in range(1,67):
    for i in range(j,67):
        a[i] += a[i-j]
print("partitions", a[66], "core states through g=23", sum(a[3*g-3] for g in range(2,24)))
print("native arithmetic availability:", shutil.which("g++"), shutil.which("clang++"),
      ctypes.util.find_library("gmp"))
```
