```python
from functools import cache
from itertools import groupby, product
from math import comb, factorial, prod
from fractions import Fraction
from shutil import which
from ctypes.util import find_library
from time import monotonic

@cache
def df(d):
    return prod(range(1, 2*d+2, 2))

def groups(t):
    return [(v, len(list(it))) for v, it in groupby(t)]

@cache
def N(t):
    n = len(t)
    h = sum(t) - n + 3
    if not n or h < 0 or h % 3:
        return 0
    g = h // 3
    if 2*g-2+n <= 0:
        return 0
    if g == 0:
        return factorial(n-3) * prod(map(df,t)) // prod(map(factorial,t))
    if n == 1:
        return df(t[0])
    d, rest = t[0], t[1:]
    if d == 1:
        return 3*(2*g-2+len(rest))*N(rest)
    gr = groups(rest)
    total = 0
    for v,m in gr:
        if v+d == 0:
            continue
        a = list(rest)
        a.remove(v)
        a.append(v+d-1)
        total += m*(2*v+1)*N(tuple(sorted(a)))
    if d == 0:
        return total
    for r in range(d-1):
        s = d-2-r
        total += 12*g*N(tuple(sorted(rest+(r,s))))
    twice_split = 0
    for counts in product(*(range(m+1) for v,m in gr)):
        w = sum((v-1)*k for (v,m),k in zip(gr,counts))
        left = tuple(v for (v,m),k in zip(gr,counts) for _ in range(k))
        right = tuple(v for (v,m),k in zip(gr,counts) for _ in range(m-k))
        mult = prod(comb(m,k) for (v,m),k in zip(gr,counts))
        for r in range((-w-2)%3,d-1,3):
            s = d-2-r
            j = (w+r+2)//3
            if 0 <= j <= g:
                twice_split += (mult*comb(g,j)*N(tuple(sorted(left+(r,))))
                                *N(tuple(sorted(right+(s,)))))
    assert twice_split % 2 == 0
    return total + twice_split//2

def integral(t,g):
    t = tuple(sorted(t))
    assert sum(t)-len(t) == 3*g-3
    return Fraction(N(t), 24**g*factorial(g)*prod(map(df,t)))

def vp(x,p):
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k

assert integral((2,3),2) == Fraction(29,5760)
print("compiled arithmetic available:", which("g++"), find_library("gmp"), flush=True)
P = [1]+[0]*60
for k in range(1,61):
    for w in range(k,61):
        P[w] += P[w-k]
print("top tuples:", P[60], "all genera 2..21:", sum(P[3:61:3]), flush=True)
print("ordered degree-eligible subset pairs for DVV with first mark 2 at g=21:",
      sum(P[w]*P[59-w] for w in range(1,60,3)), flush=True)
start = monotonic()
for t in [(3,)*k+(61-2*k,) for k in (6,7,8)] + [(2,)*k+(61-k,) for k in (9,10,11)]:
    z = integral(t,21)
    exps = [vp(z.denominator,p) for p in (5,7)]
    units = [(z.numerator * pow(z.denominator//p**e,-1,p)) % p
             for p,e in zip((5,7),exps)]
    print("tuple", t, "denominator exponents (5,7)", exps,
          "scaled residues", units, "cached", N.cache_info().currsize,
          "seconds", round(monotonic()-start,2), flush=True)
    if exps[0] > 10 or exps[1] > 7:
        print("EXCESS:", t, z, flush=True)
        break
```
