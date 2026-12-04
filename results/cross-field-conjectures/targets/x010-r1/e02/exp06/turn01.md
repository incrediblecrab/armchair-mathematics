```python
import itertools
import numpy as np
import sympy as s
from scipy.optimize import linprog

Q = s.Rational
r = 4
a, b = Q(5, 4), Q(-6)
t = s.symbols("t", real=True)
L = lambda z: ((z-3)/s.Integer(4), z)
R = lambda z: ((z+6)/s.Integer(2), z)
H = [L(-s.S.One), L(a), R(b), R(s.Integer(2))]
print("Cyclic polygon vertices:", H[0], H[2], H[3], H[1])

# A+B/8 <= 9/4, with equality only on the two contact sides.
u, v = s.symbols("u v")
slack = s.expand((u-L(v)[0])*(R(v)[0]-u))
print("Product of side slacks:", slack)
X0 = [L(-s.S.One), L(s.S.One), R(s.Integer(-2)), R(s.Integer(2))]
p0 = [Q(k,109) for k in (34,52,16,7)]
J0 = [Q(k,109) for k in (68,24,14)]
for i, x in enumerate(X0):
    for k, rate in enumerate((1,r)):
        assert sum(J0[min(i,j)]*(x[k]-X0[j][k])
                   for j in range(4) if abs(i-j)==1) == p0[i]*rate*x[k]
A0, B0 = [sum(p*x[k]**2 for p,x in zip(p0,X0)) for k in range(2)]
assert A0+B0/8 == Q(9,4)
print("Verified bridge:", A0, B0, "vertical scale squared", A0/B0)

sites, labels = [], []
for name, side, lo, hi in [('L',L,-s.S.One,a), ('R',R,b,s.Integer(2))]:
    U,V = side(t)
    forms = [U, V, s.diff(U,t)*r*V-s.diff(V,t)*U]
    forms += [(U-hu)*r*V-(V-hv)*U for hu,hv in H]
    values = {lo,hi}
    for f in forms:
        poly = s.Poly(f,t)
        if not poly.is_zero:
            values.update(z for z in poly.real_roots(radicals=True)
                          if bool(lo <= z) and bool(z <= hi))
    values = sorted(values, key=lambda z: float(z))
    print(name, "dictionary contact ordinates:", values)
    labels.extend([name+str(i) for i in range(len(values))])
    sites.extend(side(z) for z in values)

n = len(sites)
edges = list(itertools.combinations(range(n),2))
X = np.array(sites,dtype=float)
M = np.zeros((2*n+1,n+len(edges)))
M[-1,:n] = 1
for i in range(n):
    M[2*i:2*i+2,i] = -X[i]*[1,r]
for col,(i,j) in enumerate(edges,n):
    M[2*i:2*i+2,col] = X[i]-X[j]
    M[2*j:2*j+2,col] = X[j]-X[i]
rhs = np.r_[np.zeros(2*n),1.]
c = np.r_[-X[:,1]**2,np.zeros(len(edges))]
res = linprog(c,A_eq=M,b_eq=rhs,bounds=(0,None),method='highs-ds')
assert res.success, res.message
print("Raw B optimizer (basis discovery only):", -res.fun, "target", B0)
print("Active masses:", [(labels[i],round(res.x[i],12)) for i in range(n) if res.x[i]>1e-9])
print("Active cables:", [(labels[i],labels[j],round(w,12))
                           for (i,j),w in zip(edges,res.x[n:]) if w>1e-9])
print("Tight dual columns:", np.flatnonzero(abs(c-M.T@res.eqlin.marginals)<1e-8).tolist())
print("Dual U in site order:", (-res.eqlin.marginals[:-1]).reshape(-1,2).tolist())
```
