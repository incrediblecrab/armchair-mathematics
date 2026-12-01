```python
from functools import cache
from itertools import product
from math import prod
import sympy as s

p, q, r, u = orders = s.symbols("p q r u")
def n(z):
    return z*z + z + 1

def gaussian(d, k, z):
    if k == 0 or k == d:
        return 1
    return n(z) if d == 3 else z+1

def D(d, x):
    return (-1)**d * sum(x**j for j in range(d+1))

@cache
def F(parts, x):
    if not parts:
        return 1
    rank = sum(d for z,d in parts)
    v = 0
    for ds in product(*(range(d+1) for z,d in parts)):
        gap = rank-sum(ds)
        if gap:
            below = tuple((z,k) for (z,d),k in zip(parts,ds) if k)
            mult = prod(gaussian(d,k,z) for (z,d),k in zip(parts,ds))
            v -= mult*D(gap,x)*F(below,x)
    return s.expand(v)

@cache
def support(zs):
    vals = []
    for x in (0,1,-1):
        v = 0
        for ds in product((1,2,3), repeat=len(zs)):
            g = 5-sum(ds)
            if g > 0:
                v += (prod(gaussian(3,k,z) for z,k in zip(zs,ds)) *
                      F(tuple(zip(zs,ds)),x) * ((-x)**g-D(g,x)))
        vals.append(s.expand(v))
    A, h, C = vals
    return tuple(map(s.factor, (A,(h-16*A-C)/4,C)))

def sep(t):
    A,B,C = t
    return s.factor(B-A-C)

cs = [support(orders[:i]) for i in range(5)]
for i,t in enumerate(cs):
    print("support", i, t, "B-A-C", sep(t))

pair = tuple(s.factor(sum(es)) for es in zip(cs[0],cs[1],support((q,)),cs[2]))
print("two-plane baseline = minus edge correction:", pair)
print("two-plane separator:", sep(pair))
trigap = sep(cs[3]) - sum(sep(support((z,))) for z in orders[:3])
print("triple surplus, factored per-plane part:", s.factor(sep(cs[3])/prod(n(z) for z in orders[:3])))
for tag,expr,vs in (("single separator",sep(cs[1]),(p,)),
                    ("pair separator",sep(pair),(p,q)),
                    ("triple surplus",trigap,(p,q,r))):
    poly = s.Poly(expr.subs({z:z+2 for z in vs}, simultaneous=True), *vs)
    co = poly.coeffs()
    print(tag, "at orders 2:",poly.TC(), "terms:",len(co),
          "min coeff:",min(co), "max coeff:",max(co), "degree:",poly.degree_list())

# Exact dominant powers in Q for the observed extremizing graph:
# one order-p plane, two order-Q planes, and just the two mixed edges.
tq = support((q,))
tqq = tuple(e.subs(p,q) for e in cs[2])
tpqq = tuple(e.subs(r,q) for e in cs[3])
g = tuple(s.expand(-cs[0][i]-cs[1][i]+tqq[i]+tpqq[i]) for i in range(3))
print("one small, two large, both mixed edges:",
      [(s.degree(e,q),s.Poly(e,q).LC()) for e in g])
print("at orders 2,8:",tuple(e.subs({p:2,q:8}) for e in g))
```
