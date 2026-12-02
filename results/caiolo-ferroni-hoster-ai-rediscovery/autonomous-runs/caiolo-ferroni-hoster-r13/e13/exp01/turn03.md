```python
from functools import cache
from itertools import combinations_with_replacement
from collections import Counter
from fractions import Fraction
from math import comb, factorial, gcd, isqrt
from time import monotonic
import numpy as np

# Independent way to bound every feasible plane selection at once.
# On a maximal flag of T_r(N*), let d_i be the number of new elements
# at step i (excluding bottom loops). The R-labels are block minima.
# Under a random labeling their order is that of independent exponential
# clocks of rates d_i. Thus the flag's expected Theorem 4.9 contribution
# depends only on d, and summing these weights is exactly gamma.
#
# Since N has rank four and is loopless, every proper flat X of T_r(N*)
# satisfies |X|-rk(X)=4-rk_N(E-X)<=3. Consequently sum_{i<r}(d_i-1)
# <=3 and d_r>=2 for n>=r+4, regardless of the chosen planes or sizes.
# A common separator for this superset would rule out the proposed
# construction at that rank, even without the upper bound n<=120.

start = monotonic()
Z = 1 << 512

@cache
def red(k):
    # Independent sets on k positions with activity -z.
    if k <= 0: return 1
    if k == 1: return 1-Z
    return red(k-1)-Z*red(k-2)

def unpack(b, degree):
    out = []
    for _ in range(degree+1):
        a = b % Z
        if a >= Z//2: a -= Z
        out.append(a)
        b = (b-a)//Z
    assert b == 0
    return tuple(out)

def components(ds):
    # If t=d_r and v=sum(ds), the packed flag polynomial is
    # (t/v!) * sum_p A_p/(t+s_p).
    # Breaks p are positions where an ascent is allowed to occur.
    # Inclusion-exclusion on the remaining marked stable positions
    # contributes red(k); unbroken segments must strictly descend.
    v = [0]
    for d in ds: v.append(v[-1]+d)
    r = len(v)
    cnt = {}
    for p in range(r-1):
        b = 1
        for q in range(p+1,r):
            u = v[q]-v[p]
            d = ds[q-1]
            b *= d * (factorial(u-1)//factorial(u-d))
            cnt[p,q] = b
    pref = [1]
    for q in range(1,r-1):
        pref.append(Z*sum(
            pref[p]*comb(v[q],v[p])*cnt[p,q]*red(q-p-(3 if p else 2))
            for p in range(q) if p == 0 or q-p >= 2))
    ans = tuple(pref[p]*comb(v[-1],v[p])*cnt[p,r-1]*
                red(r-p-(3 if p else 2)) for p in range(r-1))
    return ans,tuple(v[-1]-v[p] for p in range(r-1))

def at(ds,t):
    b,s = components(ds)
    from math import lcm
    den = lcm(*(t+x for x in s))
    packed = sum(y*(den//(t+x)) for x,y in zip(s,b))
    return tuple(Fraction(t*y,den*factorial(sum(ds)))
                 for y in unpack(packed,len(ds)//2))

def checkpoint():
    # Build exactly the shared-line example from its subset ranks,
    # enumerate saturated flags by block sizes, and independently check
    # the expected-label computation against the interval-kernel result.
    sizes = (2,1,1,1,2,1,2,1)
    groups = []
    off = 0
    for a in sizes:
        groups.append(((1<<a)-1)<<off)
        off += a
    full = (1<<off)-1
    r = 7
    def rk(x):
        y = sum(1<<i for i,g in enumerate(groups) if x&g != g)
        h = min(4,min(2,(y&7).bit_count())+min(2,(y&56).bit_count())+
                (y>>6).bit_count())
        if any(y&u == y for u in (79,151)): h = min(h,3)
        return min(r,x.bit_count()-4+h)
    rho = list(map(rk,range(full+1)))
    flats = [[] for _ in range(r+1)]
    for x,h in enumerate(rho):
        if all(rho[x|1<<i]>h for i in range(off) if not x>>i&1):
            flats[h].append(x)
    @cache
    def flags(x):
        if x == full: return {():1}
        out = Counter()
        for y in flats[rho[x]+1]:
            if x&y == x:
                d = (y^x).bit_count()
                for tail,c in flags(y).items():
                    out[(d,)+tail] += c
        return out
    f = flags(flats[0][0])
    g = [Fraction() for _ in range(4)]
    for d,c in f.items():
        for j,y in enumerate(at(d[:-1],d[-1])): g[j] += c*y
    assert tuple(g) == (85,5901,27101,7996),g
    print("shared-line checkpoint: flags, block profiles, gamma",
          sum(f.values()),len(f),tuple(map(int,g)),flush=True)

def cone(ds):
    # Substitute d_r=2+u and clear the positive denominator.
    # Coefficients in u are themselves polynomials in z. Common strict
    # separator signs on them suffice for EVERY real d_r>=2.
    b,s = components(ds)
    prod = [1]
    for t in s:
        h = 2+t
        prod = [h*prod[0]] + [x+h*y for x,y in zip(prod,prod[1:])] + [prod[-1]]
    out = [0]*len(s)
    for a,t in zip(b,s):
        h = t+2
        q = prod[-1]
        for j in reversed(range(len(s))):
            out[j] += q*a
            q = prod[j]-h*q
        assert q == 0
    for y in out:
        g = unpack(y,len(ds)//2)
        d = gcd(*g)
        assert d and min(g)>0,(ds,g)
        yield tuple(x//d for x in g)

def exact_sign(g,t,j):
    a,b = t.as_integer_ratio()
    d = len(g)-1
    return (-1)**j*sum(x*(-a)**i*b**(d-i) for i,x in enumerate(g))

def simple_between(lo,hi):
    # Float roots merely propose a rational; only integer signs certify.
    mid = (lo*hi)**0.5
    for bits in range(24):
        b = 1<<bits
        a = round(mid*b)
        if a>0 and lo < a/b < hi: return Fraction(a,b)
    return Fraction(mid).limit_denominator(1<<28)

def test(r):
    weights = set()
    for pos in combinations_with_replacement(range(r),3):
        ds = [1]*(r-1)
        for i in pos:
            if i<r-1: ds[i] += 1
        weights.update(cone(ds))
    k = (r-1)//2
    lows,highs = [float("inf")]*k,[0.0]*k
    for g in weights:
        roots = np.roots([float(x/g[-1]) for x in reversed(g)])
        if any(abs(x.imag)>1e-7*max(1,abs(x.real)) or x.real>=0 for x in roots):
            print("rank",r,"unseparated auxiliary cone weight (not a matroid):",g,flush=True)
            return
        roots = sorted(-x.real for x in roots)
        for j,x in enumerate(roots):
            lows[j] = min(lows[j],x)
            highs[j] = max(highs[j],x)
    overlaps = [j+1 for j in range(k-1) if highs[j]>=lows[j+1]]
    if overlaps:
        print("rank",r,"cone common-gap screen inconclusive at",overlaps,
              "root magnitude ranges",list(zip(lows,highs)),flush=True)
        return
    seps = [simple_between(highs[j],lows[j+1]) for j in range(k-1)]
    mins = [min(exact_sign(g,t,j) for g in weights) for j,t in enumerate(seps,1)]
    assert all(v>0 for v in mins)
    print("rank",r,"ALL packings, all sizes: prefix profiles",comb(r+2,3),
          "distinct primitive cone weights",len(weights),"separators",list(map(str,seps)),
          "strict minimum signed integer evaluations",mins,flush=True)

checkpoint()
for r in range(5,22):
    if monotonic()-start>210: break
    test(r)
```
