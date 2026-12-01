```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product, combinations
from math import comb, gcd
import sympy as sp
from sympy.polys.rings import ring

K, q = ring("q", sp.ZZ)
zero, one = K.zero, K.one
z = sp.Symbol("z")

@cache
def gb(n,k):
    return one if k in (0,n) else gb(n-1,k-1) + q**k*gb(n-1,k)

@cache
def fh(c,a,b,R):
    if R == 0:
        return (one,), (one,)
    rows = [[zero]*(r+1) for r in range(R)]
    for i,j,k in product(range(c+1),range(a+1),range(b+1)):
        r = i+j+k
        if r >= R:
            continue
        n = gb(c,i)*gb(a,j)*gb(b,k)*q**((c-i)*(j+k))
        for e,v in enumerate(fh(i,min(j,k),max(j,k),r)[0]):
            rows[r][e] += n*v
    F, H = [zero]*(R+1), [zero]*R
    for r,row in enumerate(rows):
        d = R-r
        for e,v in enumerate(row):
            u = v if d%2 else -v
            for j in range(e,e+d):
                F[j] += u
                H[j] += u
            F[e+d] += u
    return tuple(F),tuple(H)

@cache
def residual_counts(coeff):
    p = sp.Poly.from_list(coeff[::-1],z,domain=sp.ZZ)
    s = p.sqf_part()
    return s.degree(),int(s.count_roots(-sp.oo,0)),int(s.count_roots(0,sp.oo))

slopes, repeated, limit_counts = Counter(), Counter(), Counter()
for c,a,b in product(range(1,4),range(1,6),range(1,6)):
    if a>b:
        continue
    for R in range(max(5,c+a+b-2),c+a+b+1):
        H = fh(c,a,b,R)[1]
        # Expand H(-1+y)=sum_k B_k(q)y^k, retaining the leading q-term of each B_k.
        B = [sum((H[j]*(comb(j,k)*(-1)**(j-k)) for j in range(k,R)),zero)
             for k in range(R)]
        pts = [(k,int(p.degree()),int(p.LC)) for k,p in enumerate(B) if p]
        E = max(d for k,d,v in pts)
        m = min(k for k,d,v in pts if d==E)
        fixed = pts[0][0]
        possible = {Fraction(e-d,l-k) for (k,d,_),(l,e,_) in combinations(pts,2)
                    if e>d}
        records = []
        for s in sorted(possible):
            peak = max(d*s.denominator-k*s.numerator for k,d,v in pts)
            edge = [(k,v) for k,d,v in pts if d*s.denominator-k*s.numerator==peak]
            if len(edge)<2:
                continue
            lo,hi = edge[0][0],edge[-1][0]
            vals = dict(edge)
            p = [vals.get(k,0) for k in range(lo,hi+1)]
            content = gcd(*p)
            p = tuple(v//content for v in p)
            deg,neg,pos = residual_counts(p)
            assert neg+pos == deg
            slopes[s] += hi-lo
            if deg < hi-lo:
                repeated[s] += 1
            records.append((str(s),p,neg,pos))
        assert fixed + sum(len(p)-1 for _,p,_,_ in records) == m
        limit_counts[m] += 1
        if (c,a,b) in {(1,1,5),(3,1,5)}:
            print("(c,a,b,R)",(c,a,b,R),"q degree",E,"limit multiplicity",m,
                  "identically at -1",fixed,
                  "(s, primitive residual ascending, distinct negative, positive)",records)
print("limiting multiplicity at -1 : shape count",sorted(limit_counts.items()))
print("scale exponent for x+1 : total moving roots",[(str(s),n) for s,n in sorted(slopes.items())])
print("edges with repeated residual roots",[(str(s),n) for s,n in sorted(repeated.items())])
```
