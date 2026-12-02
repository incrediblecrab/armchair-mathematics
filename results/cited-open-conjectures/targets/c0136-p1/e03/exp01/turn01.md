```python
from collections import Counter
from itertools import groupby
from functools import cache
from math import comb, factorial, prod, gcd
from fractions import Fraction
from shutil import which
from time import monotonic

@cache
def odd(d):
    return prod(range(1, 2*d+2, 2))

@cache
def N(t):
    n = len(t)
    w = sum(t)-n+3
    if not n or w < 0 or w % 3:
        return 0
    g = w//3
    if 2*g-2+n <= 0:
        return 0
    if n == 1:
        return odd(t[0])
    if g == 0:
        return factorial(n-3)*prod(map(odd,t))//prod(map(factorial,t))
    d, rest = t[0], t[1:]
    if d == 1:
        return 3*(2*g-2+len(rest))*N(rest)
    groups = tuple((j,len(tuple(v))) for j,v in groupby(rest))
    join = 0
    for j,c in groups:
        if j+d == 0:
            continue
        a = list(rest)
        a.remove(j)
        a.append(j+d-1)
        join += c*(2*j+1)*N(tuple(sorted(a)))
    if d == 0:
        return join
    for r in range((d-2)//2+1):
        s = d-2-r
        u = 1 if r == s else 2
        join += u*12*g*N(tuple(sorted(rest+(r,s))))
        def splits(i, left, right, weight, m):
            if i == len(groups):
                v = weight+r+2
                if v % 3 or not 0 <= v//3 <= g:
                    return 0
                return (m*comb(g,v//3)*N(tuple(sorted(left+(r,))))
                        *N(tuple(sorted(right+(s,)))))
            j,c = groups[i]
            return sum(splits(i+1,left+(j,)*a,right+(j,)*(c-a),
                              weight+a*(j-1),m*comb(c,a))
                       for a in range(c+1))
        z = u*splits(0,(),(),0,1)
        assert z % 2 == 0
        join += z//2
    return join

def integral(t):
    t = tuple(sorted(t))
    g = (sum(t)-len(t)+3)//3
    return Fraction(N(t),24**g*factorial(g)*prod(map(odd,t)))

def valuation(x,p):
    assert x>0
    e=0
    while x%p==0:
        x//=p
        e+=1
    return e

P=[1]+[0]*63
for j in range(1,64):
    for i in range(j,64):
        P[i]+=P[i-j]
print("partitions of 63:",P[63],
      "ordered multiset splits at remainder 62:",sum(P[i]*P[62-i] for i in range(63)),
      "native compiler:",which("g++") or which("clang++"),flush=True)
assert integral((2,2,2)) == Fraction(7,240)
for p,d,k,last in [(7,3,7,50),(5,2,11,53)]:
    t=(d,)*k+(last,)
    assert sum(t)-len(t)==63
    start=monotonic()
    I=integral(t)
    e=valuation(I.denominator,p)
    print("tuple:",t,"I:",I,"p:",p,"denominator exponent:",e,
          "unit residue:",I.numerator*pow(I.denominator//p**e,-1,p)%p,
          "seconds:",round(monotonic()-start,2),flush=True)
```

