```python
import itertools as it
import numpy as np
import sympy as s
from scipy.optimize import linprog

Q = s.Rational
e, z, r0 = Q(1,64), -Q(1001,337), Q(455,118)
r, target = r0-e, Q(11,2)
L = lambda u: (u, (5*u+11)/2)
R = lambda u: (u, 2*u-6)
V = [L(z-e**2), R(2-e), R(4+2*e), L(-1+3*e)]
det = lambda x,y: x[0]*y[1]-x[1]*y[0]
for i in range(4):
    a,b = V[i],V[(i+1)%4]
    assert det(a,b)>0
    assert all(det((b[0]-a[0],b[1]-a[1]),(c[0]-a[0],c[1]-a[1]))>0
               for c in (V[(i+2)%4],V[(i+3)%4]))
print("rho",r,"vertices CCW",V)

def system(X, rate, edges):
    n = len(X)
    M = s.zeros(2*n+1,n+len(edges))
    for i,(u,v) in enumerate(X):
        M[2*i,i],M[2*i+1,i],M[-1,i] = -u,-rate*v,1
    for k,(i,j) in enumerate(edges,n):
        for d in range(2):
            h = X[i][d]-X[j][d]
            M[2*i+d,k],M[2*j+d,k] = h,-h
    return M,s.eye(2*n+1)[:,-1]

X0 = [L(z),L(-s.S.One),R(s.Integer(2)),R(s.Integer(4))]
E0 = [(0,1),(1,2),(1,3),(2,3)]
M,b = system(X0,r0,E0)
w = M.gauss_jordan_solve(b)[0]
assert min(w)>0 and M*w==b
assert all(sum(w[i]*X0[i][d]**2 for i in range(4))==target for d in range(2))
theta = (r-1)/(r0-1)
E = list(it.combinations(range(4),2))
J0 = dict(zip(E0,w[4:]))
w1 = s.Matrix(list(w[:4])+[theta*J0.get((i,j),0)+(1-theta)*w[i]*w[j] for i,j in E])
M,b = system(X0,r,E)
assert min(w1)>0 and M*w1==b
print("old law",list(w[:4]),"old cables",dict(zip(E0,w[4:])),"reset theta",theta)

# Use the actual abscissa on each side so every polynomial has rational coefficients.
u = s.symbols('u')
S = set()
rail = set()
for i in range(4):
    a,b = V[i],V[(i+1)%4]
    m = (b[1]-a[1])/(b[0]-a[0])
    v = m*(u-a[0])+a[1]
    lo,hi = sorted([a[0],b[0]])
    absc = {lo,hi}
    for f in [u,v,r*v-m*u]+[r*(u-h)*v-u*(v-k) for h,k in V]:
        f = s.Poly(f,u)
        if f.is_zero:
            continue
        for t in s.roots(f,u):
            if t.is_real and lo<=t<=hi:
                absc.add(t)
    sites = {(t,s.expand(v.subs(u,t))) for t in absc}
    S.update(sites)
    if i in (1,3):
        rail.update(sites)
    print("side",i,"number of sites",len(sites))
X = sorted(rail,key=lambda p:float(p[0]))
print("dictionary size",len(S),"rail contacts",len(X))
for i,(t,y) in enumerate(X):
    print(i,"L" if t<0 else "R",t)

def test(label,Y):
    n = len(Y)
    edges = list(it.combinations(range(n),2))
    M,b = system(Y,r,edges)
    A = s.Matrix([[p[0]**2 for p in Y]+[0]*len(edges)])
    M = M.col_join(A)
    b = b.col_join(s.Matrix([target]))
    res = linprog(np.r_[np.zeros(n),np.ones(len(edges))],
                  A_eq=np.array(M,dtype=float),b_eq=np.array(b,dtype=float).ravel(),
                  bounds=(0,None),method="highs-ds")
    print(label,res.message)
    if not res.success:
        return
    I = [int(i) for i in np.flatnonzero(res.x>1e-10)]
    print("active variables",[(("p",Y[i][0]) if i<n else ("J",Y[edges[i-n][0]][0],Y[edges[i-n][1]][0]),
                               round(res.x[i],10)) for i in I])
    if all(t.is_Rational for t,y in Y):
        w = M[:,I].gauss_jordan_solve(b)[0]
        assert min(w)>0 and M[:,I]*w==b
        print("EXACT",list(w))
        assert sum(q*Y[i][1]**2 for q,i in zip(w,I) if i<n)==target

Y = [p for p in X if p[0].is_Rational]
test("rational rail contacts",Y)
if len(Y)!=len(X):
    test("all rail contacts",X)
```
