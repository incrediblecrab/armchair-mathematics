```python
from itertools import combinations, product
from functools import lru_cache
from math import gcd, isqrt
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

# Work homogeneously in v=(k,p,q), physical norm sqrt(k*k/2+p*p+q*q).
# After reflections and exchanging opposite edges, k>=0 and p>=q>=0.
# The three cones below are the chambers of all quadrant-wall flux signs.
nt=4
I=list(combinations(range(3),2))
W=list(product(I,I,(1,-1),range(-1,nt))) # -1 = no cap
bins=list(product(range(2),repeat=2))
@lru_cache(None)
def system(v):
    k,p,q=map(F,v)
    norm2=k*k/2+p*p+q*q
    # Rational upward bound; exact when the norm is already integral.
    N=10**4
    a=norm2*N*N
    b=isqrt(a.numerator//a.denominator)
    length=F(b+(b*b<a),N)
    rows=[]; rhs=[]
    for z in range(nt):
        A,B=F(z,nt),F(z+1,nt)
        for i,j in bins:
            def at(t):
                out=[]
                for (l,r),(d,u),f,h in W:
                    if not (l<=i<r and d<=j<u):
                        out.append(0); continue
                    wx=((i==l)*max(0,f*((1-l)*k/2-p))+
                        (i==r-1)*max(0,f*((r-1)*k/2+p)))
                    wy=((j==d)*max(0,f*((d-1)*k/2-q))+
                        (j==u-1)*max(0,f*((1-u)*k/2+q)))
                    wall=2*(t*wx+(1-t)*wy)
                    prob=max(0,min(1,t*nt-h))
                    surv=1 if h<0 else (1-prob if f==1 else prob)
                    out.append(surv*wall+(h==z)*nt*t*(1-t)*k)
                return out
            X,Y,Z=at(A),at((A+B)/2),at(B)
            for vec,t in ((X,A),([2*y-(x+w)/2 if isinstance(x+w,F)
                                  else 2*y-F(x+w,2) for x,y,w in zip(X,Y,Z)],(A+B)/2),(Z,B)):
                rows.append(tuple(map(F,vec)))
                rhs.append(length*min(t,1-t))
    return rows,rhs

def solve(cone):
    rows=[]; rhs=[]
    for v in cone:
        R,H=system(v);rows+=R;rhs+=H
    X=np.array(rows,float); Y=np.array(rhs,float)
    sol=linprog(np.r_[np.zeros(len(W)),-1],A_ub=np.c_[-X,Y],b_ub=np.zeros(len(Y)),
                A_eq=[np.r_[np.ones(len(W)),0]],b_eq=[1],method='highs')
    assert sol.success
    if -sol.fun<1-1e-8: return -sol.fun,None
    # Rationalize a maximizer, then check every Bernstein coefficient exactly.
    supp=np.flatnonzero(sol.x[:-1]>1e-10)
    for D in (12,24,48,96,192,384,1000,10000,100000):
        a=np.floor(sol.x[supp]*D).astype(int)
        e=D-int(sum(a))
        for t in np.argsort(a-sol.x[supp]*D)[:e]: a[t]+=1
        if sum(a)!=D: continue
        mix=[(int(i),F(int(j),D)) for i,j in zip(supp,a) if j]
        if all(sum(R[i]*w for i,w in mix)>=b for R,b in zip(rows,rhs)):
            return -sol.fun,mix
    return -sol.fun,None

x=(1,0,0); y=(2,1,0); z=(2,1,1); u=(0,1,0); d=(0,1,1)
def mid(a,b):
    # Projective midpoint in simplex k+p+q=1, integer primitive ray.
    c=tuple(i*sum(b)+j*sum(a) for i,j in zip(a,b))
    h=gcd(*c);return tuple(i//h for i in c)
Q=[((x,y,z),0),((y,u,z),0),((u,d,z),0)]
ok=[]; failed=[]
while Q:
    cone,depth=Q.pop(0)
    val,mix=solve(cone)
    print("depth",depth,cone,"factor",round(val,8),"exact mixture",bool(mix),flush=True)
    if mix is not None:
        ok.append((cone,mix));continue
    if depth==4:
        failed.append(cone);continue
    # Bisect the longest edge in projective coordinates.
    pts=[np.array(a)/sum(a) for a in cone]
    _,i,j=max((np.linalg.norm(pts[i]-pts[j]),i,j) for i,j in combinations(range(3),2))
    a,b,c=cone[i],cone[j],cone[3-i-j]
    v=mid(a,b);Q.extend([((a,v,c),depth+1),((v,b,c),depth+1)])
print("certified cones",len(ok),"unresolved",len(failed))
for cone,m in ok:
    print(cone,[(i,str(w)) for i,w in m])
```
