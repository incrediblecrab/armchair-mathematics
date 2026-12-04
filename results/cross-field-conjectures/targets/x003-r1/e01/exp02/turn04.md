```python
from itertools import permutations, product
from fractions import Fraction
import numpy as np
import sympy as sp

# Normalized center A/12; the arrays store columns as rows.
A = np.array([[6,-3,3],[2,6,-4],[-5,1,6]], dtype=np.int64)
s = np.array([-1,1,1], dtype=np.int64)
T = sorted(set(permutations((-1,0,1))))
H = np.array([[(x,-y,z) for x,y,z in triple] for triple in product(T,repeat=3)])
for i in (1,2):
    H[:,i] = np.roll(H[:,i],i,axis=1)
assert len(H)==216

# If alpha,beta,gamma are the coordinates of B^{-1}s, the triangles
# below bracket this ray on opposite sides of alpha=0:
# negative side: e3, e2+e3, e3-e1, all at height 1 for w=e3;
# positive side: e3, e2+e3, e1+e2+2e3, all at height 1 for w=e3-e1.
Z = np.array([[0,0,1],[0,1,1],[-1,0,1],[1,1,2]])
W = np.array([[0,0,1],[-1,0,1]])
assert (Z[[0,1,2]]@W[0]==1).all() and (Z[[0,1,3]]@W[1]==1).all()

def conditions(B):
    C = np.cross(np.roll(B,-1,axis=1),np.roll(B,-2,axis=1))
    d = (B[:,0]*C[:,0]).sum(1)
    alpha,beta,gamma = (C@s).T  # numerators with common denominator det(B)
    out = {"det":d}
    for prefix,M in [("primal",Z@B),("dual",W@C)]:
        for i in range(M.shape[1]):
            for j in range(3):
                out[f"{prefix}{i}.{j}"] = M[:,i,j]*s[j]
    out.update(beta=beta,beta_minus_alpha=beta-alpha,
               gamma_plus_alpha_minus_beta=gamma+alpha-beta,
               gamma_minus_alpha_minus_beta=gamma-alpha-beta)
    return out

# B=(A+tH)/12, with independent hexagons of perturbations. Every
# condition is affine in EACH column separately, so its minimum over
# the whole product of hexagons occurs at one of these 216 vertices.
def failed(k,n):
    g = conditions(n*A+k*H)
    return [(name,int(i)) for name,v in g.items()
            for i in np.flatnonzero(v<=0 if name=="det" else v<0)]

last = 0
for k in range(1,151):
    bad = failed(k,100)
    if bad:
        break
    last = k
else:
    raise ArithmeticError("did not locate boundary")
print("certified normalized entry radius",Fraction(last,1200),
      "next grid radius",Fraction(k,1200),"first failing rows",bad[:8])

# Identify the exact limiting polynomial(s), not a floating-point root.
# Positive scaling is unnecessary here: interpolate values at integer t.
x = sp.symbols("t")
samples = [conditions(A+j*H) for j in range(4)]
limits = {}
for name,i in bad:
    f = sp.factor(sp.interpolate([(j,int(g[name][i]))
                                  for j,g in enumerate(samples)],x))
    limits.setdefault(str(f),(name,H[i].tolist()))
print("boundary polynomials in original-scale t",limits)

# At the reported rational radius, print independently reproducible
# integer lower bounds for the determinants and all sign/cone tests.
g = conditions(100*A+last*H)
print("minimum determinant numerator",int(g["det"].min()))
for prefix in ("primal","dual"):
    print(prefix,"signed component minima",
          [int(v.min()) for name,v in g.items() if name.startswith(prefix)])
print("cone numerator minima",
      {name:int(g[name].min()) for name in
       ("beta","beta_minus_alpha","gamma_plus_alpha_minus_beta",
        "gamma_minus_alpha_minus_beta")})

# For alpha<=0, s/gamma has barycentric weights
# (1+alpha/gamma-beta/gamma, beta/gamma, -alpha/gamma).
# For alpha>=0 put h=gamma-alpha; s/h has weights
# (1-beta/h, (beta-alpha)/h, alpha/h).
# The relevant primal triangle lies entirely in orthant s, hence the
# norm at this convex combination is >= P. The corresponding dual
# covector lies in the same orthant and has norm gamma or h. Their
# product is 3 exactly, giving P*lambda(dual)<=3 throughout the region.
print("certified: no strict hit on the full six-dimensional neighborhood")
```
