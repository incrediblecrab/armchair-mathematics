```python
from fractions import Fraction as Q
from functools import cache
import sympy as s

# Strengthen the tail comparison from 1 to 11: this is enough to
# determine whether either finite closest case is also globally closest.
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

X = s.Poly(s.Symbol("x"),s.Symbol("x"),domain=s.ZZ)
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
    q,f = B
    for _ in range(d-1):
        p,e = X*p-e,p
    return p*q-e*f

@cache
def gap(p):
    rr = p.intervals(eps=s.Rational(1,2**90))
    assert sum(m for _,m in rr)==p.degree() and rr[-1][1]==1
    (a,b),_ = rr[-1]
    (c,d),_ = rr[-2]
    assert a>d
    return a-d,b-c

@cache
def best_comet(n):
    gs = []
    for k in range((n-2)//2+1):
        star = (one if k==0 else X**k)
        P = X*star-(k*X**(k-1) if k else 0*one)
        gs.append(gap(join((P,star),(P,star),n-2*k-1)))
    gl,gu = min(l for l,u in gs),min(u for l,u in gs)
    return gl,gu,tuple(k for k,(l,u) in enumerate(gs) if l<=gu)

finite,cuts = [],[]
for i,(ac,bc,m,oldcut) in enumerate(rows,1):
    h = len(ac)+len(bc)
    slope = 6*Q(m,2**20)
    assert slope>1
    dcut = oldcut
    # (g/G_n)^2 > 6^(h-17) (6*y0)^d / 32² for d>=oldcut.
    while Q(6)**(h-17)*slope**dcut <= 32**2*11**2:
        dcut += 1
    cuts.append(dcut)
    for d in range(1,dcut):
        n = h+d-1
        p = join(head(ac),head(bc),d)
        assert p.degree()==n and p.nth(n-2)==1-n
        l,u = gap(p)
        gl,gu,ks = best_comet(n)
        finite.append((l/gu,u/gl,i,d,n,ks,l,u,gl,gu,p))

print("First d with permanent ratio >11:",cuts)
print("Finite lengths checked, distinct polynomials, order range, count at n>=21:",
      len(finite),len({v[-1] for v in finite}),
      (min(v[4] for v in finite),max(v[4] for v in finite)),
      sum(1 for v in finite if v[4]>=21))
assert all(v[0]>1 for v in finite)
for label,vs in [("all",finite),("n>=21",[v for v in finite if v[4]>=21])]:
    b = min(vs,key=lambda v:v[1])
    assert b[1]<11 and all(v is b or b[1]<v[0] for v in vs)
    L,U,i,d,n,ks,l,u,gl,gu,p = b
    print(label,"unique global closest: pair,d,n,k =",i,d,n,ks,
          "ratio times 10^6:",(s.floor(L*10**6),s.ceiling(U*10**6)),
          "g times 2^72:",(s.floor(l*2**72),s.ceiling(u*2**72)),
          "G_n times 2^72:",(s.floor(gl*2**72),s.ceiling(gu*2**72)))
```
