```python
from itertools import product
from fractions import Fraction
from math import gcd, sqrt
from collections import Counter
import numpy as np
from scipy.optimize import minimize
from scipy.spatial.transform import Rotation

rng = np.random.default_rng(314159)
r = sqrt(19)/2
h,u,v = np.array([[1,1,1],[1,-1,0],[1,1,-2]])
H,U,V = 2*np.outer(h,h),3*np.outer(u,u),np.outer(v,v)
M = np.array([[3,1,-2],[-2,3,1],[1,-2,3]])
C = np.column_stack([np.cross(M[:,(i+1)%3],M[:,(i+2)%3]) for i in range(3)])
R0 = M @ (H+(U+V)/r)/12
def labels(b):
    return np.array([a for a in product(range(-3,4),repeat=3)
                     if a>(0,0,0) and sum(x*x for x in a)<=b])
Z,W = labels(9),labels(6)
L = np.vstack((Z,W))
p = len(Z)
K = [L @ T @ R0.T/6 for T in (H,U,V)]
I = np.eye(3)
def skew(x):
    a,b,c=x
    return np.array([[0,-c,b],[c,0,-a],[-b,a,0]])
G = np.array([skew(e) for e in I])
sg = np.r_[np.ones(p),-np.ones(len(W))]
def orient(x):
    n=x@x
    return ((1-n)*I+2*np.outer(x,x)+2*skew(x))/(1+n)
def embed(branch,x):
    if branch=='axial': return x[3],x[3]
    if branch=='flip': return x[3],r
    return x[3],x[4]

def optimize(branch,start,gap):
    def calc(y):
        x=y[:3]
        s,t=embed(branch,y)
        Q=orient(x)
        dQ=2*(I[:,:,None]*x[None,None,:]+x[None,:,None]*I[:,None,:]+G
              -x[:,None,None]*(I+Q)[None,:,:])/(1+x@x)
        S=np.r_[np.full(p,s),np.full(len(W),1/s)]
        T=np.r_[np.full(p,t),np.full(len(W),1/t)]
        A=K[0]+S[:,None]*K[1]+T[:,None]*K[2]
        X=A@Q.T
        signs=np.sign(X)
        norms=np.abs(X).sum(1)
        jac=np.empty((len(L),len(y)))
        for j in range(3):
            jac[:,j]=np.sum(signs*(A@dQ[j].T),axis=1)
        ds=np.sum(signs*(K[1]@Q.T),axis=1)*sg*S/s
        dt=np.sum(signs*(K[2]@Q.T),axis=1)*sg*T/t
        jac[:,3]=ds+dt if branch=='axial' else ds
        if branch=='split': jac[:,4]=dt
        jac[:,-2:]=0
        jac[:p,-2]=-1
        jac[p:,-1]=-1
        norms[:p]-=y[-2]
        norms[p:]-=y[-1]
        return norms,jac
    cache=[None,None]
    def get(y,j):
        if cache[0] is None or not np.array_equal(y,cache[0]):
            cache[:]=[y.copy(),calc(y)]
        return cache[1][j]
    bounds=[(-.70,.70)]*3+([(r/2,r-gap)] if branch=='flip' else
           [(1,sqrt(6))]*(2 if branch=='split' else 1))+[(.1,3.01),(.1,2.)]
    cons=[dict(type='ineq',fun=lambda y:get(y,0),jac=lambda y:get(y,1))]
    if branch=='split':
        grad=np.zeros(len(start)+2); grad[3:5]=[1,-1]
        cons.append(dict(type='ineq',fun=lambda y:y[3]-y[4]-gap,jac=lambda y:grad))
    f=lambda y:-y[-2]*y[-1]
    df=lambda y:np.r_[np.zeros(len(y)-2),-y[-1],-y[-2]]
    res=minimize(f,np.r_[start,1.,.5],jac=df,bounds=bounds,constraints=cons,
                 method='SLSQP',options={'ftol':2e-12,'maxiter':80})
    y=res.x.copy(); y[-2:]=0
    n=get(y,0)
    return y[:-2], n[:p].min()*n[p:].min()

# Exact arithmetic even when a proposal is numerically just above three.
def certify(branch,y,D=10**7):
    s,t=embed(branch,y)
    m,n=round(D*s/r),round(D*t/r)
    lo=int(sqrt(4*D*D/19))
    while 19*lo*lo<4*D*D: lo+=1
    hi=int(sqrt(24*D*D/19))
    while 19*hi*hi>=24*D*D: hi-=1
    if branch=='flip': m,n=min(D,max(D//2,m)),D
    else:
        m=min(hi,max(lo,m)); n=min(m,max(lo,n))
    a=D; x,b,c=(round(D*float(k)) for k in y[:3])
    N=a*a+x*x+b*b+c*c
    Q=np.array([[a*a+x*x-b*b-c*c,2*(x*b-a*c),2*(x*c+a*b)],
                [2*(x*b+a*c),a*a-x*x+b*b-c*c,2*(b*c-a*x)],
                [2*(x*c-a*b),2*(b*c+a*x),a*a-x*x-b*b+c*c]],dtype=object)
    A=Q@M@(D*H+m*U+n*V).astype(object)
    E=Q@C@(m*n*H+D*n*U+D*m*V).astype(object)
    dz=np.abs(A@Z.T).sum(axis=0)
    dw=np.abs(E@W.T).sum(axis=0)
    l=Fraction(int(min(dz)),12*D*N)
    d=Fraction(int(min(dw)),114*m*n*N)
    return l*d,(D,m,n,(a,x,b,c),l,d,Z[dz==min(dz)].tolist(),W[dw==min(dw)].tolist())

import warnings
warnings.filterwarnings('ignore',message='Values in x were outside bounds')
for branch in ('axial','split','flip'):
    records=[]
    for i in range(360):
        x=rng.uniform(-.42,.42,3)
        if i%12==0: x=rng.normal(0,.035,3)+np.array([0.,-.25,-.25])
        if i%12==1: x=rng.normal(0,.035,3)
        if branch=='axial':
            gap=0; shapes=[rng.uniform(1,sqrt(6))]
        elif branch=='split':
            gap=(0,.025,.10)[i%3]
            t=rng.uniform(1,sqrt(6)-gap); shapes=[rng.uniform(t+gap,sqrt(6)),t]
        else:
            gap=(0,.025,.10)[i%3]; shapes=[rng.uniform(r/2,r-gap)]
        y,val=optimize(branch,np.r_[x,shapes],gap)
        f,cert=certify(branch,y)
        if f>3:
            print("EXACT COUNTEREXAMPLE",branch,f,cert,flush=True)
            raise SystemExit
        diag=np.abs(orient(y[:3])@R0@h).sum()
        records.append((float(f),y,val,diag,gap,f))
    for title,subset in [('all',records),
                         ('away from endpoint/equal stretches',[a for a in records if a[4]>=.099]),
                         ('Rh off body diagonals',[a for a in records if a[3]<2.9999])]:
        if not subset: continue
        best=max(subset,key=lambda a:a[5])
        print(branch,title,'count',len(subset),'best exact-rounded product',best[5],
              'opt parameters',best[1].round(9).tolist(),'float product',best[2],
              '||Rh||1',best[3],flush=True)
    by={}
    for f,y,val,diag,gap,ex in records:
        if gap==0:
            k=round(val,6)
            if k not in by: by[k]=[0,y]
            by[k][0]+=1
    print('top distinct unconstrained local values',
          [(k,by[k][0],by[k][1].round(6).tolist()) for k in sorted(by,reverse=True)[:8]],flush=True)
```
