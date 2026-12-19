```python
from itertools import product, combinations
from collections import Counter
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.spatial import ConvexHull
import sympy as sp
from math import gcd, lcm

seams = [(i,j,1 << ((i^j)-1)) for i,j in combinations(range(4),2)]
Q = [q for q in product(range(8),repeat=4)
     if all(not(q[i]&q[j]&b) for i,j,b in seams)]
H = sorted({tuple(q.count(m) for m in range(8)) for q in Q})
h = np.array(H,dtype=int)
P = [F(3,8)]*3
# Discover candidate facets in the seven nonempty-mask coordinates, then
# independently prove the resulting description of the equal-marginal slice.
hull = ConvexHull(h[:,1:])
facets = set()
for eq in hull.equations:
    a = eq/max(abs(eq[:-1]))
    a = [F(float(z)).limit_denominator(10000) for z in a]
    d = lcm(*(z.denominator for z in a))
    a = tuple(int(z*d) for z in a)
    assert all(sum(x*y for x,y in zip(row[1:],a[:-1]))+a[-1] <= 0 for row in H)
    facets.add(a)
print("histograms, candidate full-dimensional facets:",len(H),len(facets))

# Use x=(p_3,p_5,p_6,p_7), the three double-mask-only masses and triple mass.
D = sp.Matrix([[int(bool(m&b)) for m in range(8)] for b in (1,2,4)])
B = sp.ones(1,8).col_join(D)
L,R = (0,1,2,4),(3,5,6,7)
x = sp.symbols("a b c t")
law = [None]*8
for i,val in zip(R,x): law[i]=val
fixed = sp.Matrix([1]+[sp.Rational(3,8)]*3)
for i,val in zip(L,B[:,L].inv()*(fixed-B[:,R]*sp.Matrix(x))): law[i]=val

def coeff(expr):
    poly = sp.Poly(expr,*x)
    row = [F(poly.coeff_monomial(u)) for u in x]+[F(poly.coeff_monomial(1))]
    den = lcm(*(v.denominator for v in row))
    row = [int(den*v) for v in row]
    g = gcd(*row)
    return tuple(v//g for v in row) if g else tuple(row)

positive = {coeff(-v) for v in law}
restr = {coeff(sum(4*z*v for z,v in zip(a[:-1],law[1:]))+a[-1]) for a in facets}
restr = sorted(r for r in restr-positive if any(r[:4]))
def necessary(r, others):
    res = linprog([-v for v in r[:4]],
                  A_ub=[t[:4] for t in others],b_ub=[-t[-1] for t in others],
                  bounds=[(None,None)]*4,method="highs")
    assert res.success
    return -res.fun+r[-1] > 1e-8
keep = list(restr)
for r in restr:
    if not necessary(r, sorted(positive)+[t for t in keep if t != r]):
        keep.remove(r)
print("law =",law)
print("beyond nonnegativity (coefficients of a,b,c,t,1; <=0):",keep)

# Enumerate the vertices of the proposed slice with exact linear algebra.
# At every vertex verify a rational convex combination of actual compatible
# histograms. This proves sufficiency without trusting Qhull completeness.
def vertices(ineq):
    ineq = sorted(set(ineq))
    M = sp.Matrix(ineq)
    out = set()
    for rows in combinations(range(len(ineq)),4):
        T = M[list(rows),:]
        if not T[:,:4].det(): continue
        v = tuple(T[:,:4].inv()*(-T[:,4]))
        if all(z<=0 for z in M*sp.Matrix(v+(1,))): out.add(v)
    return sorted(out)

def check(v):
    prob = [F(t.subs(dict(zip(x,v)))) for t in law]
    r = linprog(np.zeros(len(H)), A_eq=h.T,b_eq=[float(4*t) for t in prob],
                method="highs-ds")
    if not r.success: return False
    mass = [F(float(z)).limit_denominator(100000) for z in r.x]
    assert min(mass)>=0 and sum(mass)==1
    assert all(sum(z*hh[i] for z,hh in zip(mass,H))==4*prob[i] for i in range(8))
    return True

vs = vertices(positive | set(keep))
assert all(check(v) for v in vs)
print("exact verified slice vertices:",len(vs))

# Is the full-triple cutoff alone sufficient? What about one bounded pair
# intersection, obtainable by adjoining a length-three path to two ports?
for name,extra in [("triple<=1/4",[4*x[3]-1]),
                   ("one pair<=1/4",[4*(x[0]+x[3])-1]),
                   ("two pairs<=1/4",[4*(x[j]+x[3])-1 for j in (0,1)]),
                   ("all pairs<=1/4",[4*(x[j]+x[3])-1 for j in (0,1,2)]),
                   ("triple=0",[x[3]])]:
    verts=vertices(positive | {coeff(z) for z in extra})
    bad=[v for v in verts if any(sum(z*t for z,t in zip(r,v+(1,)))>0 for r in keep)]
    print(name, "vertices",len(verts),"outside",len(bad),"example",bad[:1])
```
