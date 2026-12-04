```python
import itertools as it
from fractions import Fraction as F
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Counterclockwise; integer coordinates in units of 1/12.
V12 = [(-15,9),(-12,-12),(0,-16),(15,9),(12,12)]
names = "ADCBG"
V = [tuple(sp.Rational(z,12) for z in p) for p in V12]
r = sp.Rational(17,6)
t = sp.symbols("t", real=True)
S = list(V)
labels = list(names)
for e, ((a,b),(c,d)) in enumerate(zip(V,V[1:]+V[:1])):
    u,v = a+(c-a)*t,b+(d-b)*t
    polys = [('u',u),('v',v),('T',(d-b)*u-(c-a)*r*v)]
    polys += [(names[h],r*(u-x)*v-u*(v-y)) for h,(x,y) in enumerate(V)]
    for tag,f in polys:
        if sp.expand(f)==0: continue
        for z in sp.solve(f,t):
            if z.is_real and 0<z<1:
                p = (sp.expand(u.subs(t,z)),sp.expand(v.subs(t,z)))
                if p not in S:
                    S.append(p)
                    labels.append(names[e]+names[(e+1)%5]+':'+tag)
X = np.array(S,dtype=float)
n = len(S)
pairs = list(it.combinations(range(n),2))
cols = n+len(pairs)+1
M = np.zeros((2*n+1,cols))
M[-1,:n]=1
for i,x in enumerate(X): M[2*i:2*i+2,i]=-x*[1,float(r)]
for k,(i,j) in enumerate(pairs,n):
    M[2*i:2*i+2,k]=X[i]-X[j]
    M[2*j:2*j+2,k]=X[j]-X[i]
H = np.zeros((2,cols))
H[:,:n]=-(X**2).T
H[:,-1]=1
c = np.zeros(cols); c[-1]=-1
lp=linprog(c,A_eq=M,b_eq=np.r_[np.zeros(2*n),1],A_ub=H,b_ub=[0,0],method='highs-ds')
assert lp.success,lp.message
print("Dictionary:",n,"sites. LP locator:",-lp.fun,"alpha locator:",-lp.ineqlin.marginals[0])
for i,p in enumerate(S):
    print(i,labels[i],p, "mass",round(lp.x[i],13))
print("Active cables:",[(i,j,round(lp.x[k],13)) for k,(i,j) in enumerate(pairs,n) if lp.x[k]>1e-10])

# Search for a short upper certificate: rigid motion plus positive hinges
# at vertices, with directions through dictionary sites or between such rays.
def cross(z,w): return z[...,0]*w[...,1]-z[...,1]*w[...,0]
dirs=[]
for h in range(5):
    angles=[]
    for j in range(n):
        if j==h: continue
        d=X[j]-X[h]; d=d/np.linalg.norm(d)
        if all(abs(cross(d,b))>1.e-10 for b in angles): angles.append(d)
    mid=np.array([0.,0.])-X[h]
    angles.sort(key=lambda d:np.arctan2(cross(mid,d),mid@d))
    for j in range(1,len(angles)-1): dirs.append((h,angles[j]))
    for d,b in zip(angles,angles[1:]): dirs.append((h,d+b))
# Include both limiting traces on each cut by taking the larger.
Y = np.vstack([X]+[np.linspace(X[e],X[(e+1)%5],101) for e in range(5)])
u,v=Y.T
mat=[u*u-v*v,u,float(r)*v,(float(r)-1)*u*v,-np.ones(len(Y))]
for h,d in dirs:
    z=Y-X[h]
    det=cross(d,z)
    K=float(r)*z[:,0]*v-z[:,1]*u
    mat.append(np.where(abs(det)<1.e-10,np.maximum(K,0),np.where(det>0,K,0)))
cost=np.zeros(len(mat)); cost[4]=1
res=linprog(cost,A_ub=np.array(mat).T,b_ub=-v*v,bounds=[(0,1)]+[(None,None)]*4+[(0,None)]*len(dirs),method='highs')
if res.success:
    print("Sampled hinge-dual locator (not yet a certificate):",res.x[:5])
    for (h,d),b in zip(dirs,res.x[5:]):
        if b>1.e-10:
            print("hinge",names[h],"dir",d,"b",b,"aligned sites",
                  [labels[j] for j in range(n) if j!=h and abs(cross(d,X[j]-X[h]))<1.e-9])

# Independently enumerate all two-fixed/two-sliding assignments on a rational
# mesh. Test the six kernel inequalities by exact interval intersection in q.
m=32
K=12*m
pts=[(a*m,b*m) for a,b in V12]
for (a,b),(c,d) in zip(V12,V12[1:]+V12[:1]):
    pts.extend([(a*(m-k)+c*k,b*(m-k)+d*k) for k in range(1,m)])
def det3(p,q,s):
    a,b=p; c,d=q; e,f=s
    return a*d*f*(e-c)-c*b*f*(e-a)+e*b*d*(c-a)
from functools import lru_cache
@lru_cache(None)
def D(i,j,k): return det3(pts[i],pts[j],pts[k])
best=F(0); witness=None; counts=[0,0,0,0]
for I in it.combinations(range(len(pts)),4):
    if I[1]>=5: continue
    counts[0]+=1
    i,j,k,l=I
    w=(D(j,k,l),-D(i,k,l),D(i,j,l),-D(i,j,k))
    if max(w)<=0:w=tuple(-a for a in w)
    if max(w)==min(w)==0:
        counts[1]+=1;continue
    if min(w)<=0:continue
    counts[2]+=1
    W=sum(w); pp=[pts[i] for i in I]
    A=sum(a*x*x for a,(x,y) in zip(w,pp))
    B=sum(a*y*y for a,(x,y) in zip(w,pp))
    s=F(min(A,B),W*K*K)
    if s<=best:continue
    lo=F(0); hi=None; feasible=True
    for (x,y),(xx,yy) in it.combinations(pp,2):
        a=W*x*xx*B; b=W*y*yy*A
        g=6*(A*B+a+b); h=6*a+17*b
        if g>0:lo=max(lo,F(h,g))
        elif g<0:hi=F(h,g) if hi is None else min(hi,F(h,g))
        elif h>0:feasible=False;break
        if hi is not None and hi<lo:feasible=False;break
    if feasible:
        counts[3]+=1;best=s
        witness=([tuple(F(z,K) for z in p) for p in pp],[F(z,W) for z in w],
                 F(A,W*K*K),F(B,W*K*K),lo,hi)
print("Mesh",m,"counts [distinct assignments, zero cofactor vector, unique positive law, record improvements]",counts)
print("Best nonsingular mesh score",best,float(best),"witness (sites,masses,A,B,qlo,qhi)",witness)
```
