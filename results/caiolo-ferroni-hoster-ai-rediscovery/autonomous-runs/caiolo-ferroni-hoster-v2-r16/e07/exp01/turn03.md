```python
from functools import cache
from itertools import product
from math import comb, prod
import sympy as s

# Independent flag-count check of the incidence-inverse calculation.
p,q,r,u = z = s.symbols("p q r u")
def n(x):
    return x*x+x+1

def gaussian(d,k,x):
    if k in (0,d):
        return 1
    return n(x) if d == 3 else x+1

@cache
def flags(parts, ranks):
    if not ranks:
        return 1
    total = 0
    for ds in product(*(range(d+1) for x,d in parts)):
        if sum(ds) == ranks[-1]:
            below = tuple((x,k) for (x,d),k in zip(parts,ds) if k)
            mult = prod(gaussian(d,k,x) for (x,d),k in zip(parts,ds))
            total += mult * flags(below,ranks[:-1])
    return total

def ranks(mask):
    return tuple(i+1 for i in range(4) if (mask>>i)&1)

def gamma(f):
    def beta(t):
        return sum((-1)**((t^m).bit_count())*f[m] for m in range(16) if (t&m)==m)
    return tuple(map(s.expand,(beta(15),beta(14)+beta(13)+beta(11),beta(10))))

def L(g):
    A,B,C = g
    return s.expand(4*B-9*A-7*C)

def support_g(xs):
    f = [int(not xs)]+[0]*15
    for m in range(1,16):
        rs = ranks(m)
        for ds in product((1,2,3),repeat=len(xs)):
            if sum(ds) == rs[-1]:
                f[m] += prod(gaussian(3,k,x) for x,k in zip(xs,ds))*flags(tuple(zip(xs,ds)),rs[:-1])
    return gamma(f)

sg = [support_g(z[:k]) for k in range(5)]
parts = ((p,3),(q,3))
f = [flags(parts,ranks(m)) for m in range(16)]
# Counts through the replacement hyperplane minus counts through the removed ones.
delta = gamma([flags(parts,ranks(m^8))-f[m] if m&8 else 0 for m in range(16)])
pair = gamma(f)
assert all(s.expand(a+b)==0 for a,b in zip(pair,delta))
assert all(s.expand(a+b+c+c.subs(p,q)+d)==e for a,b,c,d,e in
           zip((0,0,0),sg[0],sg[1],sg[2],pair))

ls = [L(g) for g in sg]
assert ls[0] == -28
assert s.expand(ls[1].subs(p,p+2)) == 38-13*p-17*p**2-4*p**3
assert s.expand(ls[3]-(5*(p+q+r)-22)*n(p)*n(q)*n(r)) == 0
assert ls[4] == 0
v,w=p*(p+1),q*(q+1)
formula = 9*(p**3*w+q**3*v)+5*(p**3+q**3)-12*v*w-20*(v+w)-14
assert s.expand(L(pair)-formula)==0
shift=s.Poly(formula.subs({p:p+2,q:q+2}),p,q)
print("Shifted two-plane L baseline: constant, min nonzero coeff, terms:",
      shift.TC(),min(shift.coeffs()),len(shift.coeffs()))
print("L exact supports 0,1,3,4:",ls[0],ls[1],s.factor(ls[3]),ls[4])

# For the complete graph on m planes, L = (1-C(m,2))*L0
# + (2-m)*sum_i L1_i + sum_T L3_T. Any omitted edge ADDS L(pair).
m=s.symbols('m')
lo=28*(m*(m-1)/2-1)-38*m*(m-2)+2744*m*(m-1)*(m-2)/6
print("Complete-graph lower bound in m=3+h:",s.expand(lo.subs(m,m+3)))
print("Number of edge-count triples in the numerical search:",12*40095)
```
