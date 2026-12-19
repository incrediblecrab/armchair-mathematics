```python
from pathlib import Path
from functools import cache
from fractions import Fraction
from itertools import product, accumulate
from math import prod
from collections import Counter
import importlib.util

print("Local research files:", [str(p) for p in Path(".").glob("*") if not p.name.startswith(".")][:100])
print("Optional arithmetic:", {m: importlib.util.find_spec(m) is not None for m in ("flint", "gmpy2", "numba")})

@cache
def parts(n, cap=None):
    if n == 0:
        return ((),)
    cap = min(n, n if cap is None else cap)
    return tuple((v,)+p for v in range(cap, 0, -1) for p in parts(n-v, v))

def dom(a, m):
    return all(x >= y for x,y in zip(accumulate(a+(0,)*len(m)), accumulate(m)))

def cuts(a, m):
    return [r for r in range(1,len(a)+1) if sum(a[:r]) == sum(m[:r])]

p13 = parts(13)
counts = Counter()
by_first = Counter()
for a in p13:
    for m in p13:
        if dom(a,m):
            kind = "row" if len(a)==1 else "reducible nonrow" if cuts(a,m) else "irreducible nonrow"
            counts[kind] += 1
            if kind == "irreducible nonrow":
                assert len(m)>len(a) and all(sum(a[:r])>sum(m[:r]) for r in range(1,len(m)))
                by_first[a[0]] += 1
print("Size 13:", dict(counts), "irreducible nonrows by first part:", sorted(by_first.items()))

def trim(a):
    return tuple(x for x in a if x)

@cache
def strips(a, h):
    return tuple(trim(v) for v in product(*(range(y,x+1) for x,y in zip(a,a[1:]+(0,)))) if sum(a)-sum(v)==h)

@cache
def leg(a,i,j):
    return sum(x>j for x in a[i+1:])

@cache
def psi(a, v, q, t):
    w = v + (0,)*(len(a)-len(v))
    cols = {j for x,y in zip(w,a) for j in range(x,y)}
    ans = Fraction(1)
    for i,x in enumerate(v):
        if a[i] != x:
            for j in range(x):
                if j not in cols:
                    av, aa = x-j-1, a[i]-j-1
                    lv, la = leg(v,i,j), leg(a,i,j)
                    ans *= Fraction((1-q**av*t**(lv+1))*(1-q**(aa+1)*t**la),
                                    (1-q**(av+1)*t**lv)*(1-q**aa*t**(la+1)))
    return ans

@cache
def mono(a,m,q,t):
    if not m:
        return Fraction(a==())
    if not dom(a,m):
        return Fraction(0)
    return sum((psi(a,v,q,t)*mono(v,m[:-1],q,t) for v in strips(a,m[-1])),Fraction(0))

@cache
def monic(a,m,q,t):
    if a==m:
        return Fraction(1)
    return mono(a,m,q,t)-sum(monic(a,v,q,t)*mono(v,m,0,t)
                             for v in parts(sum(a)) if v!=m and dom(a,v) and dom(v,m))

def hooks(a, firstrows=None, width=None):
    return [(x-j-1,leg(a,i,j)+1) for i,x in enumerate(a[:firstrows])
            for j in range(x if width is None else min(width,x))]

def C(a,m,k,t):
    return monic(a,m,t**k,t)*prod(Fraction(1-t**(k*x+y),1-t) for x,y in hooks(a))

checks = 0
for n in range(1,9):
    for a in parts(n):
        for m in parts(n):
            if not dom(a,m):
                continue
            for r in cuts(a,m):
                b = a[r-1]
                top = trim(tuple(x-b for x in a[:r]))
                target = trim(tuple(x-b for x in m[:r]))
                for k,t in ((2,2),(3,3)):
                    rect = prod(Fraction(1-t**(k*x+y),1-t) for x,y in hooks(a,r,b))
                    assert C(a,m,k,t)==rect*C(top,target,k,t)*C(a[r:],m[r:],k,t), (a,m,r,k)
                    checks += 1
print("Exact specialized full-coordinate split checks, sizes 1–8:", checks)
```
