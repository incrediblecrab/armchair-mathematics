```python
import itertools as it
import numpy as np
import sympy as s
from scipy.optimize import linprog

Q = s.Rational
u = s.symbols('u', real=True)
a, b = -Q(5,32), Q(5,28)
clip = Q(7,8) + u/5
V = [(-s.Integer(3),-s.Integer(2)), (s.Integer(6),-s.Integer(2)),
     (b,clip.subs(u,b)), (a,clip.subs(u,a))]
sides = [(-3,6,-s.Integer(2)), (b,6,1-u/2),
         (a,b,clip), (-3,a,1+u)]
S = set(V)
for lo,hi,v in sides:
    pol = [u,v,3*v-u*s.diff(v,u)]
    pol += [2*u*v-3*h*v+u*k for h,k in V]
    for f in pol:
        if s.expand(f) == 0:
            continue
        for r in s.polys.polytools.real_roots(f,u) if False else s.Poly(f,u).real_roots():
            if lo <= r <= hi:
                S.add((s.simplify(r),s.simplify(v.subs(u,r))))
S = sorted(S, key=lambda x:(float(x[0]),float(x[1])))
print("DICTIONARY (exact, indexed)")
for i,x in enumerate(S):
    print(i,x)

X = np.array(S,dtype=float)
n = len(X)
E = list(it.combinations(range(n),2))
M = np.zeros((2*n+1,n+len(E)))
for i,(x,y) in enumerate(X):
    M[2*i:2*i+2,i] = [-x,-3*y]
    M[-1,i] = 1
for k,(i,j) in enumerate(E,n):
    M[2*i:2*i+2,k] = X[i]-X[j]
    M[2*j:2*j+2,k] = X[j]-X[i]
rhs = np.r_[np.zeros(2*n),1.]
def support(w):
    obj = np.r_[(X**2)@w,np.zeros(len(E))]
    sol = linprog(-obj,A_eq=M,b_eq=rhs,method='highs-ds')
    assert sol.success, sol.message
    p = sol.x[:n]
    return (p@(X**2), tuple(np.flatnonzero(p>1e-8)),
            tuple(ij for ij,j in zip(E,sol.x[n:]) if j>1e-8))
# Positive perturbations select the Pareto endpoints of the coordinate faces.
L,R = support([1e-7,1]),support([1,1e-7])
def hull(l,r):
    d = r[0]-l[0]
    if np.linalg.norm(d)<1e-9:
        return [l]
    w = np.array([-d[1],d[0]])
    m = support(w)
    if w@(m[0]-l[0]) < 1e-9*np.linalg.norm(w):
        return [l,r]
    return hull(l,m)[:-1]+hull(m,r)
front = hull(L,R)
print("FRONTIER candidates: (A,B), positive mass indices, positive edges")
for v in front:
    print(*v)
print("Coordinate support values:",support([1,0])[0][0],support([0,1])[0][1])

z = s.symbols('z', real=True)
h = Q(7,8)+z/5
c,d = 2+h-3*z,2+h+3*z/2
l = (-c-s.sqrt(c**2+24*z))/4
r = (d+s.sqrt(d**2-12*z))/2
A,B = -2*l*r/3,2*(1+l)*(1-r/2)
H0,L0,R0 = s.Matrix([0,h.subs(z,0)]),s.Matrix([l.subs(z,0),1+l.subs(z,0)]),s.Matrix([r.subs(z,0),1-r.subs(z,0)/2])
T = s.Matrix([[1,1,1], [H0[0],L0[0],R0[0]], [H0[1],L0[1],R0[1]]])
p = T.inv()*s.Matrix([1,0,0])
m = tuple(sum(pi*x[j]**2 for pi,x in zip(p,[H0,L0,R0])) for j in [0,1])
print("z=0: masses (H,L,R), moments:",tuple(p),m)
assert m == (Q(529,192),Q(49,128)) == (A.subs(z,0),B.subs(z,0))
for t in [a,s.Integer(0),b]:
    print("star",t,"leaves",s.simplify(l.subs(z,t)),s.simplify(r.subs(z,t)),
          "moments",*[s.simplify(f.subs(z,t)) for f in (A,B)])
```
