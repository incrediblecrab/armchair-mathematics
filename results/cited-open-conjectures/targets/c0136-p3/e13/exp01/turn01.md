```python
from functools import cache
from itertools import groupby, product
from math import comb, factorial, prod
from fractions import Fraction
from shutil import which

@cache
def df(d):
    return prod(range(1, 2*d + 2, 2))

@cache
def N(A):
    n = len(A)
    if not n:
        return 0
    g, rem = divmod(sum(A) - n + 3, 3)
    if rem or g < 0 or 2*g - 2 + n <= 0:
        return 0
    if g == 0:
        return factorial(n-3) * prod(df(d) for d in A) // prod(factorial(d) for d in A)
    if n == 1:
        return df(A[0])
    d, R = A[0], A[1:]
    if d == 1:
        return 3 * (2*g - 2 + len(R)) * N(R)
    groups = [(x, len(tuple(v))) for x, v in groupby(R)]
    joins = 0
    for x, m in groups:
        if d == x == 0:
            continue
        i = R.index(x)
        B = tuple(sorted(R[:i] + R[i+1:] + (d+x-1,)))
        joins += m * (2*x+1) * N(B)
    if d < 2:
        return joins
    handle = sum(N(tuple(sorted(R + (a, d-2-a)))) for a in range(d-1))
    sep = 0
    for counts in product(*(range(m+1) for x, m in groups)):
        L = tuple(x for (x,m),j in zip(groups,counts) for _ in range(j))
        U = tuple(x for (x,m),j in zip(groups,counts) for _ in range(m-j))
        mult = prod(comb(m,j) for (x,m),j in zip(groups,counts))
        for a in range(d-1):
            h, r = divmod(sum(L)-len(L)+a+2, 3)
            if r or not 0 <= h <= g:
                continue
            sep += (mult * comb(g,h) * N(tuple(sorted(L+(a,))))
                    * N(tuple(sorted(U+(d-2-a,)))))
    assert sep % 2 == 0
    return joins + 12*g*handle + sep//2

def C(g,A):
    return 24**g * factorial(g) * prod(map(df,A))

def v5(x):
    assert x
    v = 0
    while x % 5 == 0:
        v += 1
        x //= 5
    return v

A0 = (2,2,4,8)
assert Fraction(N(A0), C(5,A0)) == Fraction(27629,33177600)
A = (2,)*12 + (58,)
c, z = C(24,A), N(A)
I = Fraction(z,c)
print("witness: degree, dimension =", sum(A), 3*24-3+len(A))
print("I =", I)
print("v5(C), v5(N), N mod 5^19 =", v5(c), v5(z), z % 5**19)
print("N/5^v5(N) mod 125 =", (z//5**v5(z)) % 125)
unit = (I.numerator//5**v5(I.numerator) *
        pow(I.denominator//5**v5(I.denominator), -1, 125)) % 125
print("v5(I), unit(I) mod 125 =", v5(I.numerator)-v5(I.denominator), unit)
print("DVV states =", N.cache_info().currsize)

@cache
def parts(w,n):
    if w == n == 0:
        return 1
    if n <= 0 or w < n:
        return 0
    return parts(w-1,n-1) + parts(w-n,n)

counts = [(n,parts(69,n)) for n in range(3,70,5)]
print("upper-bound scan targets by length =", counts, "total =", sum(t for _,t in counts))
print("compiled scan support =", which("g++") or which("clang++"))
```
