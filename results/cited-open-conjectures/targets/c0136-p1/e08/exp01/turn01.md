```python
from functools import cache
from fractions import Fraction
from itertools import groupby, product
from math import comb, factorial, gcd, lcm, prod
from shutil import which
from time import monotonic

# B(D) = 24^g g! prod_i (2d_i+1)!! <prod_i tau_{d_i}>_g.
# In this normalization the merge coefficient is 2d_j+1,
# the nonseparating coefficient is 12g, and the ordered separating
# coefficient is binom(g,h)/2.
@cache
def odd(d):
    return prod(range(1, 2*d+2, 2))

@cache
def B(D):
    n = len(D)
    t = sum(D) - n + 3
    if not n or t < 0 or t % 3:
        return 0
    g = t // 3
    if 2*g - 2 + n <= 0:
        return 0
    if g == 0:
        return (factorial(n-3) * prod(odd(x) for x in D)
                // prod(factorial(x) for x in D))
    if n == 1:
        return odd(D[0])
    return step(D, 0)

def step(D, idx):
    n = len(D)
    g = (sum(D)-n+3)//3
    a = D[idx]
    R = D[:idx] + D[idx+1:]
    if a == 1:
        return 3*(2*g-2+len(R))*B(R)
    groups = [(x, sum(1 for _ in it)) for x, it in groupby(R)]
    ans = 0
    for x, m in groups:
        if x+a == 0:
            continue
        j = R.index(x)
        merged = tuple(sorted(R[:j]+R[j+1:]+(a+x-1,)))
        ans += m*(2*x+1)*B(merged)
    if a < 2:
        return ans
    for r in range((a-2)//2+1):
        s = a-2-r
        ans += 12*g*(1+(r != s))*B(tuple(sorted(R+(r,s))))
    # Fix one labeled mark on the right, removing the factor 1/2.
    pin = R[-1]
    free = R[:-1]
    G = [(x, sum(1 for _ in it)) for x, it in groupby(free)]
    for counts in product(*(range(m+1) for _,m in G)):
        left = tuple(x for (x,m),k in zip(G,counts) for _ in range(k))
        w = sum(left)-len(left)
        mult = prod(comb(m,k) for (x,m),k in zip(G,counts))
        right = tuple(x for (x,m),k in zip(G,counts) for _ in range(m-k))+(pin,)
        for r in range((-w-2)%3, a-1, 3):
            h = (w+r+2)//3
            if 0 <= h <= g:
                b = B(tuple(sorted(left+(r,))))
                if b:
                    ans += (mult*comb(g,h)*b
                            * B(tuple(sorted(right+(a-2-r,)))))
    return ans

def integral(D):
    g = (sum(D)-len(D)+3)//3
    return Fraction(B(D), 24**g*factorial(g)*prod(odd(x) for x in D))

def vp(x,p):
    assert x
    e = 0
    while x%p == 0:
        x //= p
        e += 1
    return e

def partitions(w, lo=1):
    if w == 0:
        yield ()
    for i in range(lo,w+1):
        for rest in partitions(w-i,i):
            yield (i,)+rest

def stripped(x):
    for p in (2,3):
        while x%p == 0:
            x //= p
    return x

print("Native arithmetic/compiler availability:",
      [(x,which(x)) for x in ("g++","clang++","gcc")],flush=True)
assert integral((2,2,2)) == Fraction(7,240)
primes = (5,7,11,13,17,19,23,29,31,37,41,43,47)
t0 = monotonic()
L = 1
for p in primes:
    d = (p-1)//2
    k = 25//d
    D = tuple(sorted((d,)*k+(73-k*(d-1),)))
    I = integral(D)
    e = vp(I.denominator,p)-vp(I.numerator,p)
    unit = I*p**k
    residue = (unit.numerator*pow(unit.denominator,-1,p))%p if unit.denominator%p else None
    L = lcm(L,stripped(I.denominator))
    print("W",p,D,"denominator valuation",max(0,e),
          "scaled residue",residue,flush=True)
    if p == 7 or e > k:
        print("reduced",I,flush=True)
    if e > k:
        assert step(D,len(D)-1) == B(D)
        print("EXCESS independently verified",flush=True)
        break
else:
    # First disjoint slices of the exhaustive scan: largest part >= 48.
    # Their union includes every W tested above whose largest part meets the cut.
    N = 0
    H = {5:{},7:{}}
    for tail in range(25):
        for small in partitions(tail):
            D = tuple(x+1 for x in small)+(73-tail,)
            I = integral(D)
            N += 1
            L = lcm(L,stripped(I.denominator))
            for p,k in ((5,12),(7,8)):
                e = vp(I.denominator,p)
                H[p][e] = H[p].get(e,0)+1
                if e > k:
                    assert step(D,len(D)-1) == B(D)
                    print("EXCESS",D,I,p,e,flush=True)
                    raise SystemExit
    print("largest part >=48:",N,"partitions; histograms",H,flush=True)
    print("LCM on slices and W:",[(p,vp(L,p)) for p in primes],flush=True)
print("seconds",round(monotonic()-t0,2),"memo",B.cache_info(),flush=True)
```
