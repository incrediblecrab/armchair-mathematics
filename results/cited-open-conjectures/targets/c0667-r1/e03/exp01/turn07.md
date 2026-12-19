```python
from fractions import Fraction as Q
from functools import cache
from math import isqrt
import sympy as s

rows = [
    ("20200","2110110",570099,14), ("300200","30110110",394354,16),
    ("203000","2210101200",411719,11), ("4000200","400110110",297459,17),
    ("3010200","310110110",366564,12), ("2020200","202110110",449012,10),
    ("2020110","2120011110",500678,7), ("2021010","212001200",475421,9),
    ("50000200","5000110110",236719,17), ("40010200","4010110110",283071,11),
    ("30020200","3002110110",353546,8), ("30021010","3012001200",362416,8),
    ("30200200","3200110110",332590,8), ("30200110","3110110110",359145,8),
    ("20300200","2030110110",345707,8), ("20120200","2012110110",485246,6),
    ("21020200","2102110110",422050,6)
]

X = s.Poly(s.Symbol("x"), s.Symbol("x"), domain=s.ZZ)
one = X**0

@cache
def head(code):
    digits = iter(map(int,code))
    def visit():
        D,V = one,0*one
        for _ in range(next(digits)):
            p,e = visit()
            V,D = V*p+D*e,D*p
        return X*D-V,D
    r = visit()
    assert next(digits,None) is None
    return r

def join(A,B,d):
    p,e = A
    for _ in range(d-1):
        p,e = X*p-e,p
    q,f = B
    return p*q-e*f

bits = 80
S = 1 << bits

def top_two(p):
    # p(x) = x^(n mod 2) H(x²); all roots of H are real and nonnegative.
    n = p.degree()
    co = list(map(int,p.all_coeffs()))
    assert not any(co[1::2])
    h = co[::2]
    base = [v << (bits*j) for j,v in enumerate(h)]

    @cache
    def above(m):
        # Taylor coefficients of S^deg(H) H((m+t)/S), low degree first,
        # by repeated synthetic division. Descartes is exact for real roots.
        a = base.copy()
        changes, prev = 0,0
        while a:
            for j in range(1,len(a)):
                a[j] += m*a[j-1]
            v = a.pop()
            if v:
                sign = 1 if v>0 else -1
                changes += prev == -sign
                if changes == 2:
                    return 2
                prev = sign
        return changes

    bounds = []
    for rank in (1,2):
        l,u = 0,n*S
        assert above(l)>=rank and above(u)<rank
        while u-l>1:
            m = (l+u)//2
            if above(m)>=rank:
                l=m
            else:
                u=m
        bounds.append((isqrt(l*S),isqrt(u*S)+1))
    (l1,u1),(l2,u2) = bounds
    assert l1>u2
    return l1-u2,u1-l2  # gap bounds, scaled by S

cuts, extra = [],[]
for i,(ac,bc,m,old) in enumerate(rows,1):
    h = len(ac)+len(bc)
    d = old
    slope = 6*Q(m,2**20)
    assert slope>1 and d>=5 and h+d-1>=16
    while Q(6)**(h-17)*slope**d <= 32**2*11**2:
        d += 1
    cuts.append(d)

    # The original 159 cases already have all-comet gap certificates.
    # Only the strip between the two certified tail cutoffs is new.
    for j in range(old,d):
        n = h+j-1
        p = join(head(ac),head(bc),j)
        assert p.degree()==n and p.nth(n-2)==1-n
        lo,hi = top_two(p)
        M,k = max(((k-1)**(n-2*k-2),k) for k in range(3,(n-2)//2+1))
        lower_squared_ratio = Q(lo**2*M,S**2)
        extra.append((lower_squared_ratio,i,j,n,k))

print("First permanent ratio >11 by pair:",cuts)
print("Extra exact gap isolations:",len(extra),"extra order range:",
      (min(v[3] for v in extra),max(v[3] for v in extra)))
r,i,d,n,k = min(extra)
print("Smallest certified extra lower ratio, rounded down at scale 1000:",
      isqrt(10**6*r.numerator//r.denominator),
      "at (pair,d,n,comparator k):",(i,d,n,k))
print("Extra cases not yet certified >11:",
      [(i,d,n,k) for r,i,d,n,k in extra if r<=121])
print("Total finite cases before strengthened tails:",sum(d-1 for d in cuts))
```
