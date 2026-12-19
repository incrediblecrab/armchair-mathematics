```python
import itertools as it
import math
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import minimize
from scipy.spatial.transform import Rotation

C = np.array([[-1,1,4],[4,-1,1],[1,4,-1]])
K = np.array([[-3,5,17],[17,-3,5],[5,17,-3]])
vs = [v for v in it.product(range(-3,4),repeat=3)
      if v>(0,0,0) and sum(x*x for x in v)<=14]
G = np.array([v for v in vs if v[0]%2==v[1]%2==v[2]%2])
F = np.array([v for v in vs if sum(v)%2==0])
gkeep = np.array([tuple(v) not in ((1,-1,-1),(1,1,-1)) for v in G])
fkeep = np.array([tuple(v) not in ((0,0,2),(1,0,-1)) for v in F])
u = np.array([-1,-1,1])
c = C[:,1]
qref = (2,3,-1,2)
q0 = (28144581806390,6144481667870,6398684988115,12983185926006)

def R(q):
    s,x,y,z = q
    return np.array([[s*s+x*x-y*y-z*z,2*(x*y-s*z),2*(x*z+s*y)],
                     [2*(x*y+s*z),s*s-x*x+y*y-z*z,2*(y*z-s*x)],
                     [2*(x*z-s*y),2*(y*z+s*x),s*s-x*x-y*y+z*z]])

def product(q,r):
    s,x,y,z = map(int,q)
    t,i,j,k = map(int,r)
    p = (s*t-x*i-y*j-z*k,s*i+x*t+y*k-z*j,
         s*j+y*t+z*i-x*k,s*k+z*t+x*j-y*i)
    d = math.gcd(*p)
    return tuple(e//d for e in p)

A0 = R(qref)/sum(i*i for i in qref)
R0 = R(np.array(q0,dtype=float))/sum(float(i)**2 for i in q0)
uh, ch = u/np.linalg.norm(u), c/np.linalg.norm(c)
def spin(axis,t):
    return Rotation.from_rotvec(axis*t).as_matrix()

v0,v1 = A0@c,R0@c
theta = np.arctan2(uh@np.cross(v0,v1),v0@v1)
psi = ch@Rotation.from_matrix(A0.T@spin(uh,-theta)@R0).as_rotvec()

# Impose x_2=0 and y_1=-y_3, where x=B^T u and y=B^{-1}u.
# Then (x_1-x_3)(-2y_3)=2 u.u=6 exactly. Check when the
# corresponding four coefficient vectors really attain both minima.
def data(par):
    t,s,b = par[:3]
    M = spin(uh,t)@A0@spin(ch,s)
    A,E = M@C,M@K
    y = u@E
    a = -y[0]/y[2]
    scales = np.array([a,b,1.])
    p0 = u@(a*A[:,0]-A[:,2])
    f0 = -2*y[2]
    p = abs((G[gkeep]*scales)@A.T).sum(1)
    f = abs((F[fkeep]/scales)@E.T).sum(1)
    return np.r_[p/p0-1,f/f0-1],a

def cons(t):
    m,a = data(t)
    return np.r_[m-t[3],a-.5,1-a]

rng = np.random.default_rng(4137)
peaks = []
for k in range(25):
    z = np.array([theta,psi,35681/50846,0.])
    if k:
        z[:3] += rng.uniform(-.035,.035,3)
    res = minimize(lambda t:-t[3],z,method="SLSQP",
                   constraints=[dict(type="ineq",fun=cons)],
                   bounds=[(theta-.30,theta+.30),(psi-.30,psi+.30),
                           (.51,.95),(-.3,.3)],
                   options=dict(ftol=5e-13,maxiter=70))
    peaks.append((min(data(res.x)[0]),*res.x[:3]))

margin,t,s,b = max(peaks)
print("guided non-forced relative slack:",margin,"angles,b,a:",t,s,b,data((t,s,b))[1])

def check(q,b):
    M = np.array(R(tuple(map(int,q))),dtype=object)
    h = sum(k*k for k in q)
    A,E = M@C,M@K
    y = u@E
    if y[2]==0:
        return None
    a = Fr(-int(y[0]),int(y[2]))
    if a<=0 or int(u@A[:,1])!=0:
        return None
    T = math.lcm(a.denominator,b.denominator)
    i,j = int(a*T),int(b*T)
    p = abs((A*[i,j,T])@G.T).sum(0)
    f = abs((E*[T*j,T*i,i*j])@F.T).sum(0)
    P = Fr(int(min(p)),h*T)
    Q = Fr(int(min(f)),76*h*i*j)
    slack = min(Fr(int(min(p[gkeep])),int(min(p))),
                Fr(int(min(f[fkeep])),int(min(f))))-1
    return (P*Q/2,q,a,b,P,Q,slack)

def approximants(x):
    return sorted({Fr(float(x)).limit_denominator(d)
                   for d in (1,2,3,4,5,6,8,10,12,16,24,32,48,64,96,128,256,512,1024)})
left = approximants(np.tan(t/2)/np.linalg.norm(u))
right = approximants(np.tan(s/2)/np.linalg.norm(c))
bs = approximants(b)
best = simplest = widest = None
eq = n = 0
for L,H in it.product(left,right):
    q = product(product((L.denominator,*(L.numerator*u)),qref),
                (H.denominator,*(H.numerator*c)))
    for b in bs:
        rec = check(q,b)
        if rec is None:
            continue
        n+=1
        score,q,a,b,P,Q,slack = rec
        if best is None or score>best[0]:
            best=rec
        if score>3:
            print("COUNTEREXAMPLE:",rec)
            raise SystemExit
        if score==3 and len({a,b,Fr(1)})==3:
            eq+=1
            cost = max(map(abs,q))+max(a.numerator,a.denominator,b.numerator,b.denominator)
            if simplest is None or cost<simplest[0]:
                simplest=(cost,rec)
            if widest is None or slack>widest[-1]:
                widest=rec
print("exact rational cases, distinct-stretch equalities:",n,eq)
print("simplest equality (cost, (score,q,a,b,P,Q,non-forced slack)):",simplest)
print("widest equality:",widest)
print("best:",best)
```
