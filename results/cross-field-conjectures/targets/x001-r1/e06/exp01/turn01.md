```python
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm
import sympy as sp

# A certified outer polygon for the requested projection: replace azimuths
# by correlated signs with E[S_theta T_phi] = cos(theta-phi)/sqrt(2).
# The remaining Alice meridians are e1,e2,(h,r),(h,-r).
def rays4():
    rays = []
    for i, j in combinations(range(4), 2):
        for v in (1, -1):
            x = [0]*4
            x[i], x[j] = 1, v
            rays.append(tuple(x))
    return rays + [(1,)+s for s in product((1,-1), repeat=3)]

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

R = rays4()
S = [(1,)+s for s in product((1,-1), repeat=3)]
# Verify completeness by intersecting every independent triple of sign planes.
from math import gcd
from functools import reduce
found = set()
for tri in combinations(S,3):
    K = sp.Matrix(tri)
    w = [int((-1)**i * K[:,[j for j in range(4) if j!=i]].det())
         for i in range(4)]
    g = reduce(gcd,w,0)
    if g:
        g *= 1 if next(x for x in w if x)>0 else -1
        found.add(tuple(x//g for x in w))
assert set(R)==found

# Exact angular sign model for Alice angles i*pi/4, i=0,...,3.
# The other four angular settings use opposite signs; k=4 is a subset.
low = {(1,)*j+(-1,)*(4-j) for j in range(1,5)}
p = {s:F(7 if s in low else 1,32) for s in S}
assert sum(p.values())==1
c = sp.sqrt(2)/2
ux,uy = (1,c,0,-c),(0,c,1,c)
gaps = []
for w in R:
    d = sum(p[s]*abs(dot(w,s)) for s in S)
    gap = sp.simplify(sp.Rational(d.numerator,d.denominator)**2 -
                      (dot(w,ux)**2+dot(w,uy)**2)/2)
    assert gap.is_nonnegative is True, (w,gap)
    gaps.append(gap)
print("angular zonotope: all",len(R),"rays certified; exact squared gaps",
      sorted(set(map(str,gaps))),flush=True)

# For each meridian chamber ray, q is its expected |s.h| on each
# reflection orbit. A nonnegative ray budget lambda costs Q*lambda <= 1.
orbits = [((1,1,u,v),(1,-1,v,u)) for u,v in product((1,-1),repeat=2)]
groups = {}
for w in R:
    q = tuple(F(abs(dot(s,w))+abs(dot(t,w)),2) for s,t in orbits)
    groups.setdefault(q,[]).append(w)
qs = list(groups)
Q = sp.Matrix(4,len(qs),lambda i,j:sp.Rational(qs[j][i]))
budgets = set()
for d in range(1,5):
    for J in combinations(range(len(qs)),d):
        for I in combinations(range(4),d):
            E = Q.extract(I,J)
            if E.det()==0:
                continue
            z = E.inv()*sp.ones(d,1)
            if min(z)<=0 or max(Q[:,list(J)]*z)>1:
                continue
            budgets.add(tuple((j,F(int(x.p),int(x.q))) for j,x in zip(J,z)))
budgets = sorted(budgets)
print("meridian ray cost types",len(qs),"nonzero exact budget vertices",
      len(budgets),flush=True)

def upper(points):
    # Positive-normal hull from top to right.
    keep = []
    for x,y in sorted(set(points),reverse=True):
        if not keep or y>keep[-1][1]:
            keep.append((x,y))
    out = []
    for p0 in reversed(keep):
        while len(out)>=2:
            (x,y),(u,v) = out[-2:]
            if (u-x)*(p0[1]-v)-(v-y)*(p0[0]-u)<0:
                break
            out.pop()
        out.append(p0)
    return out

ts = list(map(F,["1/8","1/4","1/2","3/4","7/8"]))
def hr(t):
    return ((1-t*t)/(1+t*t),2*t/(1+t*t))
bob = [hr(t) for t in [F(0),*ts,F(1)]]
for t in ts:
    h,r = hr(t)
    choices = []
    cuts = {F(0)}
    for q in qs:
        pts = [(abs(w[0]+h*(w[2]+w[3]))*z,
                abs(w[1]+r*(w[2]-w[3]))*v)
               for w in groups[q] for z,v in bob]
        H = upper(pts)
        choices.append(H)
        for (x,y),(u,v) in zip(H,H[1:]):
            cuts.add((u-x)/(y-v))
    cuts = sorted(cuts)
    probes = [(a+b)/2 for a,b in zip(cuts,cuts[1:])]+[cuts[-1]+1]
    pts = set()
    for slope in probes:
        zz = [max(P,key=lambda xy:xy[0]+slope*xy[1]) for P in choices]
        for budget in budgets:
            pts.add(tuple(sum(l*zz[j][i] for j,l in budget) for i in (0,1)))
    H = upper(pts)
    norms = [x*x+y*y for x,y in H]
    print("Alice t",t,"outer vertices in (A,B/sqrt(2))",
          [(str(x),str(y)) for x,y in H],
          "max squared",max(norms),"largest mixed squared",
          max((v for v,(x,y) in zip(norms,H) if x*y),default=None),flush=True)
```
