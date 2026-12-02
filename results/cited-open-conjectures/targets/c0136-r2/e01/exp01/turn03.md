```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod

@cache
def df(k):
    return prod(range(k, 0, -2))

def sort(xs):
    return tuple(sorted(xs))

@cache
def splits(xs):
    groups = tuple(Counter(xs).items())
    out = []
    for ks in product(*(range(m+1) for _,m in groups)):
        left = tuple(x for (x,m),k in zip(groups,ks) for _ in range(k))
        right = tuple(x for (x,m),k in zip(groups,ks) for _ in range(m-k))
        mult = prod(comb(m,k) for (_,m),k in zip(groups,ks))
        out.append((left, right, sum(left)-len(left)+2, mult))
    return out

@cache
def W(ds):
    n = len(ds)
    g, rem = divmod(sum(ds)-n+3, 3)
    if not n or rem or g < 0 or 2*g-2+n <= 0:
        return 0
    if g == 0:
        return factorial(n-3)*prod(df(2*x+1) for x in ds)//prod(factorial(x) for x in ds)
    if n == 1:
        return df(2*ds[0]+1)
    d, t = ds[0], ds[1:]
    if d == 1:
        return 3*(2*g-2+len(t))*W(t)
    z = 0
    for b,m in Counter(t).items():
        if b+d:
            i = t.index(b)
            z += m*(2*b+1)*W(sort(t[:i]+t[i+1:]+(b+d-1,)))
    if d == 0:
        return z
    for a in range(d-1):
        z += 12*g*W(sort((a,d-2-a)+t))
    for left,right,base,m in splits(t[:-1]):
        for a in range((-base)%3, d-1, 3):
            h = (a+base)//3
            if 0 <= h <= g:
                u = W(sort((a,)+left))
                if u:
                    z += m*comb(g,h)*u*W(sort((d-2-a,t[-1])+right))
    return z

def integral(g,ds):
    assert sum(ds) == 3*g-3+len(ds)
    return Fraction(W(sort(ds)), 24**g*factorial(g)*prod(df(2*x+1) for x in ds))

def residue(y,p):
    return y.numerator*pow(y.denominator,-1,p)%p if y.denominator%p else None

# Test the triangular step independently of the KdV calculation:
# both sides should be zero below the top tuple and the same unit at the top.
for p,q in [(5,5),(7,7),(11,3)]:
    s = (p-1)//2
    checks = failures = 0
    top = []
    for r in range(s):
        g = s*q+r
        for bs in combinations_with_replacement(range(s+1),q):
            d = 3*g+q-2-sum(bs)
            predicted = (pow(df(p-2)**q*24**r*factorial(r),-1,p)
                         if bs[0] == s else 0)
            a = residue(p**q*integral(g,bs+(d,)),p)
            b = residue(p**q*integral(g,(0,0)+bs+(d+2,)),p)
            checks += 1
            if bs[0] == s:
                top.append((r,a,b))
            if a != predicted or b != predicted:
                failures += 1
                print("failure",p,q,r,bs,d,a,b,predicted,flush=True)
    print("triangular p,q,tuple-remainder pairs,failures,top:",p,q,checks,failures,top,flush=True)

W.cache_clear()
splits.cache_clear()

# q=p^2 is the first point where even floor(q/p^2) contributes
# to the gap between the Hodge upper bound and the conjectured exponent.
p,q,s = 5,25,2
for r in (0,1):
    g,d = s*q+r,p*q+3*r-2
    I = integral(g,(s,)*q+(d,))
    z = 5**q*I
    actual = residue(z,5)
    print("p,g,q,r,d,I,scaled residue,predicted:",
          p,g,q,r,d,I,actual,pow(df(3)**q*24**r*factorial(r),-1,5),flush=True)
```
