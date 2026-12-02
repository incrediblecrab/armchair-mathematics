```python
from fractions import Fraction as Q
from itertools import product, combinations
from math import hypot, floor
import sympy as sp

# Uniform small-bad-mass certificate for KG(9,2). Choose a greedy
# matching 01,23,45,67. The 12 good cells are the four anchors and the
# eight spokes to point 8. The 24 bad cells join distinct anchor groups.
# Set bad mass b=1 by homogeneity; g is the total good mass.
E = list(combinations(range(9), 2))
H = sp.Matrix([[int(bool(set(e) & set(f))) for f in E] for e in E])
anchors = [E.index((2*i,2*i+1)) for i in range(4)]
G = [[anchors[i], E.index((2*i,8)), E.index((2*i+1,8))] for i in range(4)]
good = sum(G, [])
bad = sorted(set(range(36))-set(good))
L = sp.Matrix([[int(x in group) for group in G] for x in good])
V = sp.Matrix([[int(x in group[1:]) for group in G] for x in good])
assert H.extract(good,good)-L*L.T == V*(sp.ones(4)-sp.eye(4))*V.T
for x in bad:
    hits = [[H[x,j] for j in group] for group in G]
    assert sorted(map(sum,hits)) == [0,0,2,2]
    assert all(v[0]==1 for v in hits if sum(v)==2)

# A good row of the Gram trial is its group unit vector. Each bad row
# chooses two nonnegative coordinates k,l in its touched groups, of
# squared norm <=1. Hence every bad-bad squared error is <=1. Also
# D_bad>=0 by weighted Turan. Add the positive part of the weighted
# good residual to the good principal block of the PSD trial. Its
# negative energy <= half its squared norm (trace zero, <=1 positive
# eigenvalue). Thus good slack >= 3/4 sum(c_i-g/4)^2 + S_i*S_j/2
# for ANY two groups i,j, where c_i and S_i are group and spoke mass.
#
# Average this bound over a bad row of mass distribution w_bad/b.
# For that row let z,t be the fractions of the two group masses that
# it misses. Each misses only one spoke, no heavier than its own
# greedy anchor, so 0<=z,t<=1/2 (use zero for an empty group).
# Its mixed slack / (2b) is A*c_i+B*c_j-3g/16, with A,B below.
# Moreover S_i*S_j >= z*t*c_i*c_j.
#
# For fixed k,l and group masses the combined bound is multi-affine
# in z,t. It suffices to check corners of boxes. At a corner, minimize
# exactly over all real c_i,c_j, even allowing negative trial masses.
# The other two groups' squared deviations are minimized at equal loads.
def coefficients(z,t,k,l):
    A = Q(3,4)-(1-k)**2-(2*k-Q(1,4))*z
    B = Q(3,4)-(1-l)**2-(2*l-Q(1,4))*t
    f = z*t/2
    return (3*f/(16*(3+f)),
            3*(A+B)/(2*(3+f))-Q(3,8),
            -1-(A+B)**2/(3+f)-(A-B)**2/(Q(3,2)-f))

# Verify the square completion as a polynomial identity independently.
A,B,f,g,u,v = sp.symbols("A B f g u v")
ci,cj = g/4+u+v,g/4+u-v
raw = (sp.Rational(3,4)*((ci-g/4)**2+(cj-g/4)**2+2*u**2)
       + f*ci*cj + 2*(A*ci+B*cj-3*g/16) - 1)
mn = (3*f*g**2/(16*(3+f)) +
      (3*(A+B)/(2*(3+f))-sp.Rational(3,8))*g
      -1-(A+B)**2/(3+f)-(A-B)**2/(sp.Rational(3,2)-f))
assert sp.cancel(raw-mn-(3+f)*(u+(A+B+f*g/4)/(3+f))**2
                 -(sp.Rational(3,2)-f)*(v+(A-B)/(sp.Rational(3,2)-f))**2)==0

N, scale = 24, 256
records = []
for i,j in product(range(N), repeat=2):
    z0,z1,t0,t1 = (Q(d,2*N) for d in (i,i+1,j,j+1))
    # Floating point only proposes the two rational Gram coordinates.
    k0,l0 = float(1-(z0+z1)/2),float(1-(t0+t1)/2)
    d = max(1.,hypot(k0,l0))
    k,l = Q(floor(scale*k0/d),scale),Q(floor(scale*l0/d),scale)
    assert min(k,l)>=0 and k*k+l*l<=1
    for z,t in product((z0,z1),(t0,t1)):
        records.append((coefficients(z,t,k,l),(z,t,k,l)))

def valid(K):
    return all(a>=0 and 2*a*K+b>=0 and (a*K+b)*K+c>=0
               for (a,b,c),_ in records)

for K in range(1,201):
    if valid(K):
        break
else:
    raise ArithmeticError("no certified threshold")
margin,worst = min((((a*K+b)*K+c,point)
                    for (a,b,c),point in records),key=lambda p:p[0])
print("exact boxes:",N*N,"exact corner polynomials:",len(records))
print("whole KG(9,2) cone with g/b >=",K,"certified, independent of density")
print("equivalently b/n <=",Q(1,K+1))
print("minimum certified (3D/4-s^-)/b² at threshold:",margin,
      "at (z,t,k,l) =",worst)
print("remaining bad-mass window after turn 9:",Q(1,K+1),"< b/n < 1/8")
```
