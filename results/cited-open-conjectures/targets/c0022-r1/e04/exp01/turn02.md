```python
from fractions import Fraction as F
import sympy as sp

# Inspect one quotient for which BOTH endpoint tests actually pass.
# Quotient: flags of the split Cayley hexagon H(7), adjacent when incident
# with the same point or line. Its array is {14,7,7,7,7,7;1,1,1,1,1,2}.
x = sp.symbols("x")
q, m = 7, 6
k = 2*q
B, C = [k]+[q]*(m-1), [0]+[1]*(m-1)+[2]
K = [1]
for j in range(1,m+1):
    K.append(K[-1]*B[j-1]//C[j])

def horner_bounds(poly, lo, hi):
    a = b = F(0)
    for h in sp.Poly(poly,x).all_coeffs():
        terms = [z*w for z in (a,b) for w in (lo,hi)]
        a, b = min(terms)+F(h), max(terms)+F(h)
    return a,b

for d,t in [(12,1),(13,4),(13,5),(13,6),(13,7)]:
    odd = d%2
    a = [k-B[j]-C[j] for j in range(m)]
    if odd:
        a.append(k-C[m]-2*t)
    p = [sp.Integer(1),x-a[0]]
    for j in range(1,len(a)):
        p.append(sp.expand((x-a[j])*p[-1]-B[j-1]*C[j]*p[-2]))
    char = sp.Poly(p[-1],x)
    roots = char.intervals(eps=sp.Rational(1,10**18))
    assert len(roots)==len(a) and all(mult==1 for _,mult in roots)
    lo,hi = map(F,roots[-1][0])
    u = [p[j]/sp.prod(B[:j]) for j in range(len(a))]
    if not odd:
        u.append(sp.Integer(0))
    u += [-u[d-j] for j in range(len(u),d+1)]
    margins = []
    for i in range(m+1,d-1):
        D = [sp.expand(i*i*(1-u[h])-h*h*(1-u[i])) for h in (d-1,d)]
        intervals = [horner_bounds(f,lo,hi) for f in D]
        assert all(l>0 or h<0 for l,h in intervals)
        if all(l>0 for l,h in intervals):
            # Report small exact enclosing intervals with denominator 1000.
            margins.append((i,[(sp.floor(1000*l),sp.ceiling(1000*h)) for l,h in intervals]))
    norms = [horner_bounds(u[j],lo,hi) for j in range(len(a))]
    assert all(l>0 for l,h in norms)
    ml = F(sum(K),sum(K[j]*h*h for j,(l,h) in enumerate(norms)))
    mh = F(sum(K),sum(K[j]*l*l for j,(l,h) in enumerate(norms)))
    print("d,t",d,t,"antisymmetric charpoly",sp.factor(char.as_expr()))
    print("theta1 in", (lo,hi), "winning i and bounds on 1000*D:",margins,
          "multiplicity strictly between",ml.__floor__(),mh.__ceil__())

# Local voltage certificate independent of q, for even d=2m.
# In a thick generalized m-gon choose three disjoint length-m geodesics
# between two opposite incidence vertices. Their edges are the flags below.
# Each pair of paths forms an apartment. Opposite flags in it have exactly
# two quotient geodesics (c_1=...=c_{m-1}=1,c_m=2). An even double
# would split them between the two middle-layer lifts: apartment voltage 1.
def theta_obstruction(n):
    P = [[(r,j) for j in range(n)] for r in range(3)]
    edgeids = {}
    def cycle(vertices):
        mask = 0
        for a,b in zip(vertices,vertices[1:]+vertices[:1]):
            e = tuple(sorted((a,b)))
            mask ^= 1 << edgeids.setdefault(e,len(edgeids))
        return mask
    rows = [(cycle(P[r]+P[s][::-1]),1) for r,s in [(0,1),(1,2),(2,0)]]
    rows += [(cycle([p[j] for p in P]),0) for j in (0,-1)]
    basis = {}
    for v,_ in rows:
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        if v:
            basis[v.bit_length()] = v
    lhs = rhs = 0
    for v,b in rows:
        lhs ^= v
        rhs ^= b
    assert (lhs,rhs)==(0,1)
    print("m",n,"coefficient rank",len(basis),"augmented rank",len(basis)+1,
          "XOR of three apartment and two triangle equations:",(lhs,rhs))
for n in (4,6):
    theta_obstruction(n)

# For odd d, a shortest closed walk of voltage 1 must be an induced d-cycle:
# a repeat or chord splits it into shorter closed walks, one of voltage 1.
# An induced cycle of length >=4 in a line graph projects to a cycle of the
# same length in the incidence graph, which is bipartite. No odd d is possible.
```
