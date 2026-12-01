```python
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import comb

@cache
def euler(j):
    if j <= 1:
        return (1,)
    p = euler(j-1)
    return tuple(((k+1)*p[k] if k < len(p) else 0) +
                 ((j-k)*p[k-1] if k else 0) for k in range(j))

@cache
def U(r, n):
    H = [comb(n-1, r-1)] + [0]*(r-1)
    for j in range(r-1):
        w = comb(n, j)*comb(n-j-1, r-j-1)
        for k, a in enumerate(euler(j)):
            for i in range(1, r-j):
                H[k+i] += w*a
    return tuple(H)

def expand(r, g):
    H = [0]*r
    for i, a in enumerate(g):
        for j in range(r-2*i):
            H[i+j] += a*comb(r-1-2*i, j)
    return tuple(H)

@cache
def gamma(r, n):
    H = U(r, n)
    g = []
    for i in range((r-1)//2+1):
        g.append(H[i] - sum(a*comb(r-1-2*j, i-j) for j,a in enumerate(g)))
    assert expand(r, g) == H
    return tuple(g)

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c, b*b
    a,b,c,d = g
    return (b*b*c*c-4*a*c**3-4*d*b**3-27*d*d*a*a+18*a*b*c*d,
            b*b*c*c)

def eval_negative(g, p, q):
    d = len(g)-1
    return sum(a*(-p)**i*q**(d-i) for i,a in enumerate(g))

assert U(3,4) == (3,11,3)
for r in range(5,9):
    endpoints = []
    triples = cases = 0
    min_raw = min_ratio = None
    step = gamma(r,r)
    assert U(r,r) == euler(r)
    for n in range(r+2,25):
        # C[-2] >= h iff at least two elements lie outside B.
        hist = [0]*(n+1)
        for C in combinations(range(n),r):
            if sum(C) % n == 0:
                hist[C[-2]] += 1
        for h in range(n-1,-1,-1):
            hist[h] += hist[h+1]
        for h in range(r,n-1):
            M = hist[h]
            g0 = tuple(a-b for a,b in zip(gamma(r,n),gamma(r,h)))
            gM = tuple(a-M*b for a,b in zip(g0,step))
            assert min(g0+gM)>0
            assert gM[0] == comb(n-1,r-1)-comb(h-1,r-1)-M
            triples += 1
            cases += M+1
            endpoints.extend([g0,gM])
            g = g0
            for m in range(M+1):
                D, den = disc(g)
                if D <= 0:
                    print("NONPOSITIVE DISCRIMINANT", (r,n,h,m), "M", M,
                          "gamma",g,"H ascending",expand(r,g),"D",D,flush=True)
                    if D < 0:
                        raise SystemExit
                if min_raw is None or D < min_raw[0]:
                    min_raw = (D,(n,h,m))
                if min_ratio is None or D*min_ratio[1] < min_ratio[0]*den:
                    min_ratio = (D,den,(n,h,m),g)
                g = tuple(a-b for a,b in zip(g,step))

    # Look for low-height rational separators valid simultaneously for
    # every endpoint; by affinity they then hold even for real 0 <= m <= M.
    cuts = []
    for i in range(1,len(step)-1):
        for height in range(2,101):
            for p in range(1,height):
                z = Fraction(p,height-p)
                if cuts and z <= cuts[-1]:
                    continue
                if all((-1)**i * eval_negative(g,z.numerator,z.denominator)>0
                       for g in endpoints):
                    cuts.append(z)
                    break
            else:
                continue
            break
        else:
            break
    D, den, arg, g = min_ratio
    print("r",r,"triples",triples,"prefixes",cases,
          "min D and (n,h,m)",min_raw,
          "min normalized D",Fraction(D,den),"at",arg,"gamma",g,
          "common negative-t separators",[str(-z) for z in cuts],flush=True)
```
