```python
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd, comb, prod
from collections import Counter

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def primitive(a):
    g = gcd(*a)
    if not g:
        return None
    if next(x for x in a if x) < 0:
        g = -g
    return tuple(x//g for x in a)

def cross(a,b):
    x,y,z = a
    u,v,w = b
    return y*w-z*v, z*u-x*w, x*v-y*u

def chambers(forms):
    # Projectivize the positive orthant to the triangle sum(c)=1.
    # Sample both incident open faces at the interior of every arrangement edge.
    planes = {primitive(a) for a in forms if min(a)<0<max(a)}
    planes.update([(1,0,0),(0,1,0),(0,0,1)])
    incidence = {a:set() for a in planes}
    for a,b in combinations(planes,2):
        v = primitive(cross(a,b))
        if v is not None and min(v)>=0:
            incidence[a].add(v)
            incidence[b].add(v)
    M = 1+3*max(abs(x) for a in planes for x in a)**2
    for a,vs in incidence.items():
        vs = list(vs)
        if len(vs)<2:
            continue
        j = next(j for j in range(3)
                 if vs[0][j]*sum(vs[1]) != vs[1][j]*sum(vs[0]))
        vs.sort(key=lambda v:F(v[j],sum(v)))
        for v,w in zip(vs,vs[1:]):
            for h in [-1,1]:
                d = tuple(M*(v[i]+w[i])+h*a[i] for i in range(3))
                if min(d)>0:
                    yield d

def setup(k):
    R = list(product(*(range(a+1) for a in k)))
    dirs = chambers(product(*(range(-a,a+1) for a in k)))
    orders = {tuple(sorted(range(len(R)),key=lambda i:dot(R[i],d))) for d in dirs}
    masks = set()
    for order in orders:
        m = 0
        for i in order:
            m |= 1<<i
            masks.add(m)
    return R,orders,masks

def unrestricted_vertices(k,R):
    L = [tuple(a-2*x for a,x in zip(k,h)) for h in R]
    mass = [prod(comb(a,x) for a,x in zip(k,h)) for h in R]
    V = set()
    for d in chambers(L):
        s = [w*(1 if dot(v,d)>=0 else -1) for w,v in zip(mass,L)]
        V.add(tuple(sum(t*v[i] for t,v in zip(s,L)) for i in range(3)))
    return sorted(V)

def suffices(B,r):
    # For b=B/256, b.u <= sqrt(sum r_j u_j^2) by weighted Cauchy.
    if any(x and not y for x,y in zip(B,r)):
        return False
    return sum(F(x*x,y) for x,y in zip(B,r) if y)<=256**2

for k in [(6,1,1),(5,2,1),(4,3,1),(4,2,2),(3,3,2)]:
    R,orders,masks = setup(k)
    V = unrestricted_vertices(k,R)
    assert all(min(b)>=0 for b in V)
    cert = [sum(1<<i for i,r in enumerate(R) if suffices(b,r)) for b in V]
    units = [1<<R.index(tuple(int(i==j) for j in range(3))) for i in range(3)]
    active = [m for m in masks if all(m&bit for bit in units)]
    surviving = [m for m in active if not all(m&t for t in cert)]
    deg_masks = {d:sum(1<<i for i,r in enumerate(R) if sum(r)==d) for d in range(9)}
    print(k, "strict orders",len(orders),"distinct prefixes",len(masks),
          "all classes active",len(active),"unrestricted exposed vertices",len(V),
          "single-signature CS exclusions among active", len(active)-len(surviving),
          "remaining by degree",sorted(Counter(max(d for d,t in deg_masks.items() if m&t)
                                                for m in surviving).items()),flush=True)
```
