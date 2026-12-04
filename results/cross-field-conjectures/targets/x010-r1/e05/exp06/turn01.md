```python
import itertools
from fractions import Fraction
import numpy as np
import sympy as s
from scipy.optimize import linprog

Q = s.Rational
A0, B0 = Q(5,2), Q(45,4)
V = [(s.Integer(k),s.Integer(2*k*k-5)) for k in range(-2,3)] + [(s.Integer(2),Q(9,2)),(s.Integer(-2),Q(7,2))]
t = s.symbols('t', real=True)
S = set(V)
for (a,b),(c,d) in zip(V,V[1:]+V[:1]):
    du,dv = c-a,d-b
    u,v = a+t*du,b+t*dv
    polys = [u,v,dv*u-4*du*v] + [3*u*v-4*i*v+j*u for i,j in V]
    for f in polys:
        p = s.Poly(f,t)
        if p.degree() not in (1,2):
            continue
        for z in p.real_roots():
            if z >= 0 and z <= 1:
                S.add((s.expand(u.subs(t,z)),s.expand(v.subs(t,z))))
S = sorted(S,key=lambda x:tuple(map(float,x)))
N = len(S)
X = np.array(S,dtype=float)
pairs = list(itertools.combinations(range(N),2))
M = np.zeros((2*N+1,N+len(pairs)))
for i,(u,v) in enumerate(X):
    M[2*i:2*i+2,i] = [-u,-4*v]
    M[-1,i] = 2.5-u*u
for k,(i,j) in enumerate(pairs,N):
    M[2*i:2*i+2,k] = X[i]-X[j]
    M[2*j:2*j+2,k] = X[j]-X[i]
obj = np.r_[11.25-X[:,1]**2,np.zeros(len(pairs))]
sol = linprog(obj,A_eq=M,b_eq=np.r_[np.zeros(2*N),1.],method="highs-ds")
assert sol.success, sol.message
Rnum = -sol.fun
print("S size",N,"numerical slope",Rnum,"rational guess",Fraction(Rnum).limit_denominator(10**5))
print("index, exact site, primal mass, dual field (sign chosen for nonnegative work)")
for i,x in enumerate(S):
    print(i,x,round(sol.x[i],9),np.round(-sol.eqlin.marginals[2*i:2*i+2],8))
print("positive cables",[(ij,round(z,9)) for ij,z in zip(pairs,sol.x[N:]) if z>1e-8])

# Fix centre-to-neighbour horizontal cable force to one on each flank.
# Parametrize the leaf by its height H, so r=4*y*H/(3*H+b).
y,H,R = s.symbols('y H R',real=True)
b = 6*y-9
r = 4*y*H/(3*H+b)
mc = (b+5)/(20*y)  # this flank's share of centre mass
my = (3*H-5)/(3*y*(H-b))
mr = (5-3*b)/(3*r*(H-b))
m = mc+my+mr
da = s.factor(A0*m-my*y**2-mr*r**2)
db = s.factor(mc*25+my*b**2+mr*H**2-B0*m)
print("flank deficit",da)
print("flank gain",db)
print("flank gain - R*deficit",s.factor(db-R*da))
print("anchor residuals",da.subs({y:1,H:3}),db.subs({y:1,H:3}))
best = None
witness = None
for i in range(25):
    yy = 1+Q(i,96)
    for j in range(73):
        hh = 3+Q(j,48)
        rr = r.subs({y:yy,H:hh})
        if hh>4+rr/4 or not yy<rr<=2:
            continue
        D = da.subs({y:yy,H:hh})
        G = db.subs({y:yy,H:hh})
        if D>0:
            val = G/D
            if best is None or val>best[0]:
                best = (val,yy,hh,rr)
            if float(val)>Rnum+1e-7 and witness is None:
                witness = (val,yy,hh,rr)
print("best exact sampled flank slope, y,H,r:",best,"decimal",float(best[0]))
print("first rational flank above numerical dictionary slope:",witness)
```
