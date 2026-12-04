```python
import itertools as it
import numpy as np
import sympy as s
from scipy.optimize import linprog

Q = s.Rational
a,b = -Q(5,32),Q(5,28)
x = s.symbols('x',real=True)
V = [(-3,-2),(6,-2),(b,Q(51,56)),(a,Q(27,32))]
V = [tuple(map(s.sympify,v)) for v in V]
S = set(V)
for lo,hi,v in [(-3,6,s.Integer(-2)),(b,6,1-x/2),(a,b,Q(7,8)+x/5),(-3,a,1+x)]:
    for f in [x,v,3*v-x*v.diff(x)]+[2*x*v-3*j*v+x*k for j,k in V]:
        if s.expand(f) != 0:
            for t in s.Poly(f,x).real_roots():
                if lo <= t <= hi:
                    S.add((t,s.simplify(v.subs(x,t))))
S = sorted(S,key=lambda v:tuple(map(float,v)))
def path(i,j):
    ids = [i,6,9,j]
    pts = [s.Matrix(S[k]) for k in ids]
    M = s.zeros(9,7)
    for k,P in enumerate(pts):
        M[2*k:2*k+2,k] = -s.diag(1,3)*P
        M[8,k] = 1
    for k in range(3):
        vec = pts[k]-pts[k+1]
        M[2*k:2*k+2,4+k] = vec
        M[2*k+2:2*k+4,4+k] = -vec
    rhs = s.eye(9)[:,-1]
    sol, = s.linsolve((M,rhs))
    assert M*s.Matrix(sol)==rhs and min(sol)>0
    mom = tuple(sum(sol[k]*P[d]**2 for k,P in enumerate(pts)) for d in (0,1))
    print("path",ids,"p,J",sol,"moments",mom,flush=True)
    return mom
F = [path(5,10),path(5,14),path(1,14)]
fac = [(0,1,F[0][1])]
for (A,B),(D,E) in zip(F,F[1:]):
    k = (B-E)/(D-A)
    fac.append((k,1,k*A+B))
fac.append((1,0,F[-1][0]))
print("target inequalities wA+tB<=C:",fac,flush=True)

# Exact elimination; the integer polynomial includes all four conjugate branches.
z,l,r = s.symbols('z l r')
h = Q(7,8)+z/5
fl = 2*l*l+(2+h-3*z)*l-3*z
fr = r*r-(2+h+3*z/2)*r+3*z
A,B = -2*l*r/3,2*(1+l)*(1-r/2)
for w,t,C in fac + [(0,1,Q(7,16))]:
    g = C-w*A-t*B
    norm = s.Poly(s.resultant(fl,s.resultant(fr,g,r),l),z).clear_denoms()[1].primitive()[1]
    print("normal",w,t,"slack at zero",g.subs({l:-Q(23,16),r:Q(23,8)}),
          "norm roots on rail",norm.intervals(inf=a,sup=b,eps=Q(1,10**7)),
          "norm",s.factor(norm.as_expr()),flush=True)

# Seek sparse exact dictionary duals in the cone of boundary hinges.
def det(v,w):
    return v[0]*w[1]-v[1]*w[0]
def sub(v,w):
    return (v[0]-w[0],v[1]-w[1])
def sg(v):
    return int(s.sign(s.expand(v)))
Sfloat = np.array(S,dtype=float)
n = len(S)
cols = [[P[0] for P in S],[3*P[1] for P in S],[2*P[0]*P[1] for P in S]]
tags = ['cx','cy','omega']
# At each pivot split ordered inward rays in all possible ways. Order by angle
# about an inward direction, using the origin, which is strictly interior.
for i,H in enumerate(S):
    if not all(v.is_Rational for v in H):
        continue
    D = [sub(P,H) for P in S]
    inward = np.arctan2(-float(H[1]),-float(H[0]))
    def angle(k):
        q = Sfloat[k]-Sfloat[i]
        return (np.arctan2(q[1],q[0])-inward+np.pi)%(2*np.pi)-np.pi
    ordered = sorted((k for k in range(n) if k!=i),key=angle)
    seen=set()
    for j,k in zip(ordered,ordered[1:]):
        if not sg(det(D[j],D[k]))>0:
            continue
        d = tuple(D[j][q]+D[k][q] for q in (0,1))
        active = tuple(m for m in range(n) if sg(det(d,D[m]))>0)
        if active in seen:
            continue
        seen.add(active)
        cols.append([s.expand(det(D[m],(S[m][0],3*S[m][1]))) if m in active else 0
                     for m in range(n)])
        tags.append((i,j,k))
K = s.Matrix(cols).T
Kn = np.array(K,dtype=float)
print("hinge columns",K.cols-3,flush=True)
for w,t,C in fac:
    g = s.Matrix([s.expand(C-w*u*u-t*v*v) for u,v in S])
    res = linprog([0]*3+[1]*(K.cols-3),A_ub=Kn,b_ub=np.asarray(g,dtype=float).ravel(),
                  bounds=[(None,None)]*3+[(0,None)]*(K.cols-3),method='highs-ds')
    if not res.success:
        print("hinge infeasible",w,t,res.message,flush=True)
        continue
    idx = np.flatnonzero(abs(res.x)>1e-8).tolist()
    coeff = s.Matrix([Q(float(res.x[i])).limit_denominator(10000000) for i in idx])
    gaps = g-K[:,idx]*coeff
    print("hinge",w,t,"coefficients",[(tags[i],c) for i,c in zip(idx,coeff)],
          "exact signs",[sg(q) for q in gaps],flush=True)
    tight=np.flatnonzero(abs(res.slack)<1e-8).tolist()
    print("tight sites",tight,"nonzero column indices",idx,flush=True)
```
