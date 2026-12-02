```python
from functools import cache
from math import comb
from fractions import Fraction

@cache
def selections(a, b, j):
    # Choose one point on each of j legs, from a thick and b thin legs.
    return sum(comb(a, i)*comb(b, j-i)*3**i*2**(j-i)
               for i in range(max(0, j-b), min(j, a)+1))

@cache
def boolean_flags(m, ranks):
    if not ranks:
        return 1
    j = ranks[-1]
    return comb(m, j)*boolean_flags(j, ranks[:-1])

@cache
def tipped_contribution(a, b, j, lower):
    # Rank-j tip-containing flat: tip and exactly j-1 whole legs.
    return sum(comb(a, i)*comb(b, j-1-i)*inside_tipped(i, j-1-i, lower)
               for i in range(max(0, j-1-b), min(j-1, a)+1))

@cache
def inside_tipped(a, b, ranks):
    if not ranks:
        return 1
    j, lower = ranks[-1], ranks[:-1]
    assert j <= a+b
    return (selections(a, b, j)*boolean_flags(j, lower)
            + tipped_contribution(a, b, j, lower))

def gamma(r, k, h):
    n = r-1
    N = 3**(k-1)*2**(r-k)
    f = [1]
    for mask in range(1, 1 << n):
        ranks = tuple(j+1 for j in range(n) if mask >> j & 1)
        j, lower = ranks[-1], ranks[:-1]
        z = tipped_contribution(k, r-k, j, lower)
        count = selections(k, r-k, j)
        if j == n:
            # Each unrelaxed circuit accounts for r partial transversals.
            count -= r*(N-h)
            z += (N-h)*boolean_flags(r, lower)
        assert count >= 0
        f.append(z + count*boolean_flags(j, lower))
    for j in range(n):
        for mask in range(1 << n):
            if mask >> j & 1:
                f[mask] -= f[mask ^ (1 << j)]
    assert min(f) >= 0
    full = (1 << n)-1
    g = [0]*4
    for s in range(1 << (n-1)):
        if not (s & (s << 1)):
            g[s.bit_count()] += f[full ^ s]
    return tuple(g)

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def value_at(g, t):
    a,b,c,d = g
    p,q = t.numerator,t.denominator
    return ((d*p+c*q)*p+b*q*q)*p+a*q**3

for r in (7,8):
    endpoints, slopes, hits, repeated = [], set(), [], []
    raw_min = norm_min = None
    tested = increasing = 0
    for k in range(1, r+1):
        N = 3**(k-1)*2**(r-k)
        base = gamma(r,k,0)
        slope = tuple(y-x for x,y in zip(base,gamma(r,k,1)))
        slopes.add(slope)
        end = tuple(x+N*y for x,y in zip(base,slope))
        assert end == gamma(r,k,N)
        endpoints.extend((base,end))
        prev, inc = None, True
        for h in range(N+1):
            g = tuple(x+h*y for x,y in zip(base,slope))
            assert min(g) > 0
            D = disc(g)
            tested += 1
            if D < 0:
                hits.append((k,h,g,D))
            if D == 0:
                repeated.append((k,h,g))
            inc &= prev is None or D > prev
            prev = D
            raw = (D,k,h,g)
            norm = (Fraction(D,(g[1]*g[2])**2),k,h,g)
            if raw_min is None or raw < raw_min:
                raw_min = raw
            if norm_min is None or norm < norm_min:
                norm_min = norm
        increasing += inc
        print("r,k,N,gamma(0):",r,k,N,base)
    assert len(slopes) == 1
    print("slope:",slopes.pop(),"tested:",tested,"negative:",len(hits),
          "zero:",len(repeated),"strictly increasing raw discriminant slices:",increasing)
    print("min (disc,k,h,gamma):",raw_min)
    print("min (disc/(B*C)^2,k,h,gamma):",norm_min)
    if hits or repeated:
        print("first negative:",hits[:1],"first zero:",repeated[:1])
    grid = sorted({Fraction(-p,q) for p in range(1,65) for q in range(1,129)},
                  key=lambda t:(abs(t.numerator)+t.denominator,t))
    pos = [t for t in grid if all(value_at(g,t)>0 for g in endpoints)]
    neg = [t for t in grid if all(value_at(g,t)<0 for g in endpoints)]
    sep = next(((u,v) for u in pos for v in neg if u<v),None)
    if sep:
        u,v = sep
        print("common separators u<v:",u,v,
              "min denominator-cleared Gamma(u):",min(value_at(g,u) for g in endpoints),
              "max denominator-cleared Gamma(v):",max(value_at(g,v) for g in endpoints))
```
