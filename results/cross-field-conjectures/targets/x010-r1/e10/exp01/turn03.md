```python
from fractions import Fraction as F
from itertools import combinations
from random import Random
from collections import Counter
from math import sqrt, copysign
import numpy as np
from scipy.optimize import linprog

# If i is a lowest (highest) occupied site on a rail, tangential
# balance forces D_i(z,y)<=0 (>=0), with y the opposite minimum
# (maximum). D_i=y*f_i-z*g_i; the factor 2 is omitted in f,g.
def fg(k,r):
    if k==1:
        return 3-r,2*r-3,1-r,2*r-1
    return 3*r-1,1-2*r,3*(r-1),3-2*r

def coef(k,y,r):
    a,b,c,d=fg(k,r)
    return -c,a*y-d,b*y

def roots(a,b,c):
    ds=b*b-4*a*c
    if ds< -1e-13*(1+b*b+abs(a*c)): return []
    w=-.5*(b+copysign(sqrt(max(ds,0.)),b))
    return [w/a,c/w] if w else [-b/(2*a)]

def clip(E,r):
    l,h,L,H=E
    h=min(h,(2*r-1)/(r-1))
    L=max(L,(2*r-3)/(3*(r-1)))
    return np.array([[l,h],[L,H]])

def tighten(E,r):
    C=clip(E,r)
    for j in range(120):
        if np.any(C[:,0]>C[:,1]+1e-10): return None
        old=C.copy()
        for i,k in enumerate((1,3)):
            l,h=old[i]
            for d in (0,1):
                y=old[1-i,d]; z=old[i,d]
                a,b,c=coef(k,y,r); val=(a*z+b)*z+c
                if val*(1-2*d)>1e-13*(1+abs(c)+abs(a*z*z)):
                    R=[t for t in roots(a,b,c) if l-1e-11<=t<=h+1e-11]
                    if not R: return None
                    C[i,d]=(min if d==0 else max)(R)
        if np.max(abs(C-old))<1e-13: break
    return C

def outer(C):
    if C is None: return None
    (l,h),(L,H)=C
    a=max(0.,(l-1)/3,1-H)
    b=min(1/3,(h-1)/3,1-L)
    c=(l+h-1)/(l*h)+(L+H-1)/(L*H)-2
    k=1/(L*H)-3/(l*h)
    if k>1e-12:a=max(a,-c/k)
    elif k< -1e-12:b=min(b,-c/k)
    elif c< -1e-12:return None
    return [a,b] if a<b+1e-9 else None

def dictionary(E,r):
    Z=[]; hubs=[(z-1,k*z-2) for k,Z in zip((1,3),(E[:2],E[2:])) for z in Z]
    for k,(l,h) in zip((1,3),(E[:2],E[2:])):
        zs=[l,h,1.,2./k,(2*r-k)/(k*(r-1))]
        for u,v in hubs:
            zs+=roots(k*(r-1),-(k+2)*(r-1)-r*u*k+v,2*(r-1)+2*r*u-v)
        Z.append(sorted(set(round(max(l,min(h,z)),12) for z in zs if l-1e-10<=z<=h+1e-10)))
    return Z

def interval(Z,r):
    X=np.array([(z-1,k*z-2) for k,zz in zip((1,3),Z) for z in zz])
    n=len(X); N=len(Z[0])
    es=[(i,i+1) for i in range(n-1) if i!=N-1]+[(i,j) for i in range(N) for j in range(N,n)]
    M=np.zeros((2*n+1,n+len(es))); M[-1,:n]=1
    ii=np.arange(n); M[2*ii,ii]=-X[:,0]; M[2*ii+1,ii]=-r*X[:,1]
    i,j=np.array(es).T; e=np.arange(len(i))+n
    for a in (0,1):
        M[2*i+a,e]=X[i,a]-X[j,a]; M[2*j+a,e]=-M[2*i+a,e]
    out=[]
    for sg in (1,-1):
        c=np.r_[sg*X[:,0]**2,np.zeros(len(i))]
        res=linprog(c,A_eq=M,b_eq=np.r_[np.zeros(2*n),1.],method="highs-ds",
                    options={"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
        if res.status==2:return None
        if not res.success:return "unresolved"
        out.append(sg*res.fun)
    return out

rng=Random(47891); stats=Counter(); gaps=[]; nonS=[]; solved=[]
seeds=[("5/8 23/12 2/3 25/24",80),("23/24 37/12 17/24 37/24",32),
       ("1/8 41/24 3/8 13/12",16),("1 29/12 17/24 31/24",16)]
cases=[(tuple(map(F,e.split())),F(r)) for e,r in seeds]
for _ in range(3500):
    l,h=sorted(rng.sample(range(1,83),2)); L,H=sorted(rng.sample(range(1,44),2))
    cases.append((tuple(F(a,24) for a in (l,h,L,H)),rng.choice(list(map(F,["5/4","2","3","4","6","12","24","60","100"])))))
for idx,(E,r) in enumerate(cases):
    if not (1/E[0]+1/E[2]>2>1/E[1]+1/E[3]): continue
    ef=tuple(map(float,E)); rf=float(r)
    coarse=outer(clip(ef,rf)); C=tighten(ef,rf); ab=outer(C)
    if ab is None:
        stats['excluded by extremal envelope']+=1
        if idx<4:print("seed excluded",idx)
        continue
    D=dictionary(ef,rf); vals=interval(D,rf)
    if idx<4: print("seed",idx, "envelope bounds",C.tolist(),"A intervals",coarse,ab,vals)
    if vals=="unresolved": stats["unresolved"]+=1;continue
    if vals is None:
        stats["dictionary empty despite envelope"]+=1
        if len(gaps)<10:gaps.append((9.,tuple(map(str,E)),str(r),C.tolist(),ab,None))
        continue
    stats["feasible dictionary face"]+=1
    dif=max(abs(v-w) for v,w in zip(ab,vals))
    if dif>2e-7: gaps.append((dif,tuple(map(str,E)),str(r),C.tolist(),ab,vals))
    else:stats["envelope sharp both ends"]+=1
    off=max(min(abs(z-d) for d in D[i]) for i in (0,1) for z in C[i])
    if off>1e-7:
        stats["envelope cut not in dictionary"]+=1
        if len(nonS)<5:nonS.append((tuple(map(str,E)),str(r),C.tolist(),ab,vals))
    if coarse and max(abs(v-w) for v,w in zip(ab,coarse))>0.02 and dif<1e-8:
        stats["large kinetic shift explained"]+=1
        if len(solved)<5:solved.append((tuple(map(str,E)),str(r),C.tolist(),ab))
print(dict(stats))
print("largest residual gaps (outer only, not competitors)",sorted(gaps,key=lambda a:-a[0])[:9])
print("non-dictionary clips",nonS)
print("kinetic examples explained by extremal constraints",solved)
```
