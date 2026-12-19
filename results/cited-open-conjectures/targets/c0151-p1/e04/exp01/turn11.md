```python
from fractions import Fraction as F
from math import factorial
from itertools import combinations
import sympy as S

A = S.Matrix([[int(4 <= (i-j) % 15 <= 11) for j in range(15)] for i in range(15)])
assert all(A[i,j] for i,j in combinations((0,5,10),2))
assert not any(all(A[i,j] for i,j in combinations(T,2)) for T in combinations(range(15),4))

# Small cut survivor: the two classes (centers, shoulders) are equitable.
w = [4,1,0,0,1]*3
Q = A*S.diag(*w)
N = sum(w)
P,T,U = [(Q**k).trace() for k in (2,3,4)]
inc = [w[i]*sum(Q.row(i)) for i in range(15)]
es = [sum(inc[(i+j)%15] for j in range(3)) for i in range(15)]
fs = [4*N*N*(4*N*N-6*P-6*e)+81*e*e for e in es]
r = S.Rational(222,19)
assert r*r-11*r-8 == -S.Rational(2,361)
ell,d = r**3-T,U-r**4
assert min(ell,d)>0
cert = S.Rational(4*N*N,9)-P+ell**2/d
print("Small survivor: weights,N,P,T,U:", w,N,P,T,U)
print("distinct cut sizes:",sorted(set(es)),"max F:",max(fs))
print("certified unnormalized moment margin at 222/19:",cert)
print("support characteristic polynomial:",S.factor(A.extract([i for i in range(15) if w[i]],
      [i for i in range(15) if w[i]]).multiply(S.diag(*(z for z in w if z))).charpoly().as_expr()))

# Determine the true spectral margin asymptotically for the full-support
# nonperiodic family, not just its lower bound from the moment certificate.
def weights(t):
    return [t**3+8*t*t,2*t*t,1,2,3*t*t,t**3+4*t*t,4*t*t,3,4,
            5*t*t,t**3,6*t*t,5,6,t*t]

z = S.symbols("z")
scales = {"macroscopic":lambda t,j: j*t**3,
          "Perron correction":lambda t,j: 2*t**3+22*t*t+j*t,
          "secondary roots":lambda t,j: j*t*t}
vals = {k:[[] for j in range(16)] for k in scales}
# Each determinant has t-degree <=45 and z-degree <=15. Exact values on
# this rectangular grid therefore determine the entire polynomial.
for t in range(46):
    coeff = list(map(int,(A*S.diag(*weights(t))).charpoly().all_coeffs()))
    for label,arg in scales.items():
        for j in range(16):
            x = arg(t,j)
            y = 0
            for c in coeff:
                y = y*x+c
            vals[label][j].append(y)

def leading(ys):
    d,top = -1,F(0)
    while any(ys):
        d += 1
        top = F(ys[0],factorial(d))
        ys = [b-a for a,b in zip(ys,ys[1:])]
    return d,top

out = {}
for k,rows in vals.items():
    pairs = [leading(row) for row in rows]
    deg = max(d for d,_ in pairs)
    coeff = S.interpolate([(j,S.Rational(c.numerator,c.denominator) if d==deg else 0)
                           for j,(d,c) in enumerate(pairs)],z)
    out[k] = S.factor(coeff)
    print(k, "highest t degree",deg,"coefficient",out[k])

assert S.expand(out["macroscopic"]-z**12*(z-2)*(z+1)**2)==0
correction = S.solve(out["Perron correction"],z)
assert len(correction)==1
roots = S.roots(out["secondary roots"],z)
assert sum(roots.values())==12
sec = sum(m*r**2 for r,m in roots.items() if r.is_positive)
# All roots are real. Polynomial convergence counts the twelve bounded
# secondary roots with multiplicity; the three escaping roots are identified
# by the macroscopic limit. The linear correction identifies the Perron root.
# N=3t^3+33t^2+21, so the 21 changes the squared bound only at order t^3.
margin4 = -4*correction[0]-sec
print("Perron correction coefficient:",correction[0],
      "; secondary positive energy / t^4 ->",sec)
print("true (4N^2/9-s+) / t^4 ->",margin4,
      "; divided by Turan deficit ->",margin4/64)
```
