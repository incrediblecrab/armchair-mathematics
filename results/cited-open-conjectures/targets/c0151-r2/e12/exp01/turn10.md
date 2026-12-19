```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import time, math
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
import numpy as np
from scipy.optimize import linprog, minimize
import sympy as sp

hs = """
357bf3bfafd7f8 3779d79fdfebf8 3797dfa7bfdbf4 3dfe76dedf5ff0 3ed3dfbfafd3f0 3fdb5ebfafd3f0 5af6dfbfafd7f0 5af7f7e7afd73c 5b6ff37fafd7b8 5fc7bf3fafd3f0 66febb6f7fbbf0 66fff2eedfafb8 6fcf7eeedf63d1 7677db7f77cbd8 767bbb7f779bf0 775b7afef71ff0 776b9fbfb7d3f0 777b1fbfb7d3f0 77b7addedf1ff0 7baf7e6f5fabf0 7baf7e775f9bf0 7cd57ef6ff9bf0 7ce7bf6f6fb3f0 7ce7bf776fb3e8 7cf67efe9f67f0 7cf67efee767cc 7cf73f776fb3e8 7d4d7ef6ffabe8 7d6e7efeaf57f0 7d6e7efeaf67e8 7d6f7eeed767d4
3797df8fdfebf4 37b3efdfd7e3f0 3cd5dfcfefebf8 3cf7d79fdfdbf0 3cfabfcfefebb8 3cfe9f9fdfdbf0 3eb5dfbf9fe3f0 3fbd5ebf9fe3f0 5a7befd7dfdbf0 5a7bfbcfefebb8 5a7edfb7dfdbf0 5a7efb6fefebb8 5af6f3f7f7f33c 5af6f76fefebb8 5fc7bf3f9fe3f0 767abf7f5fe3f0 77587efeffe3f0 7763dfbfb7e3f0
""".split()
assert len(set(hs))==49
n=11; I=np.eye(n,dtype=np.int64); one=np.ones(n,np.int64)
pairs=list(combinations(range(n),2))
rng=np.random.default_rng(20261203)
def adj(h):
    A=np.zeros((n,n),np.int64)
    for k,(i,j) in enumerate(pairs): A[i,j]=A[j,i]=(int(h,16)>>k)&1
    return A

def pd(M):
    # Fraction-free Sylvester test. No numerical inertia is trusted.
    B=[[int(v) for v in row] for row in M]
    old=1
    for i in range(len(B)):
        p=B[i][i]
        if p<=0:return False
        for j in range(i+1,len(B)):
            for k in range(j,len(B)):
                B[j][k]=(p*B[j][k]-B[i][j]*B[i][k])//old
        old=p
    return True

def vector_bound(A):
    i,j=np.where(np.triu(1-A,1))
    v=np.zeros(len(i)); H=(A+I).astype(float)
    for beta in (6.,32.,160.,800.):
        def fg(z):
            H[i,j]=H[j,i]=z
            e,U=np.linalg.eigh(H); p=np.exp(beta*(e-e[-1])); s=p.sum()
            P=(U*(p/s))@U.T
            return e[-1]+np.log(s)/beta,2*P[i,j]
        r=minimize(fg,v,jac=True,method="L-BFGS-B",
                   options={"ftol":1.e-13,"gtol":1.e-8,"maxiter":180})
        v=r.x
    scale=8192; Z=scale*(I+A)
    Z[i,j]=Z[j,i]=np.rint(scale*v).astype(np.int64)
    c=math.ceil(np.linalg.eigvalsh(Z)[-1])+1
    while not pd(c*I-Z): c+=1
    # Q=I+(J-Z/scale)/k has diagonal 1, zero on edges, Q-J/k PSD.
    # If B=P-N is the spectral split, nonedge mass h=sum_nonedges Pij²
    # is >= ||P||²/k by Schur positivity, and h² <= (s+-h)(s--h).
    # Thus F <= (1-1/k) delta, including every subtemplate of A.
    return Q(c,scale)

def clip(A):
    P=[*I,*(one-4*I)]
    for i in range(n):
        for a,b in ((0,1),(1,32),(1,16),(3,32),(1,8),(5,32),(3,16),(7,32),(1,4)):
            P.append(16*(b-a)**2*A[i]-9*b*b*I[i]-9*b*(b-2*a)*one)
    P=np.array(P); return P//np.gcd.reduce(abs(P),axis=1)[:,None]

def roundw(x,B):
    y=np.maximum(0,x); y=y/y.sum()
    b=np.floor(B*y).astype(np.int64)
    r=B-int(b.sum())
    if r:b[np.argsort(-(B*y-b))[:r]]+=1
    assert b.sum()==B
    return b

def probe(A,threshold):
    # Look for a rational point surviving BOTH the exact nonlinear clip
    # and this particular rigorous vector-density threshold. Not a violation.
    def slack(x):return (1-x)*(A@x)-9/16
    def jac(x):return (1-x)[:,None]*A-np.diag(A@x)
    eq={"type":"eq","fun":lambda x:x.sum()-1,"jac":lambda x:one}
    cons=[eq,{"type":"ineq","fun":lambda x:slack(x)-1.e-6,"jac":jac}]
    best=(-1,None)
    for j in range(10):
        x=rng.dirichlet(np.ones(n)) if j else one/n
        r=minimize(lambda x:-x@A@x,x,jac=lambda x:-2*A@x,constraints=cons,
                   bounds=[(2.e-6,.25)]*n,method="SLSQP",
                   options={"ftol":1.e-12,"maxiter":140})
        w=roundw(r.x,10**7); N=int(w.sum())
        if min(w)<=0 or min(16*(N-w)*(A@w)-9*N*N)<=0:continue
        val=Q(int(w@A@w),N*N)
        if val>best[0]:best=(val,w)
        if val>threshold:break
    return best

def dual(R,sc,z,strong):
    idx=np.flatnonzero(z>1.e-13)
    if not len(idx):return False
    for power in (40,52):
        y=[Q(round(float(z[t])*(1<<power)),int(sc[t])*(1<<power)) for t in idx]
        den=math.lcm(*(v.denominator for v in y))
        y=np.array([v.numerator*(den//v.denominator) for v in y],dtype=object)
        c=y@R[idx].astype(object)
        if max(c)<=0 and (min(c)<0 or any((y>0)&strong[idx])):return True
    return False

def tree(A,P,threshold,deadline):
    # On the sum-one plane split only the POSITIVE curvature directions
    # of density. The remaining quadratic is concave, hence every tangent
    # is an upper bound. Secants majorize the positive squares on each box.
    q=2048; B=512
    proj=I-np.ones((n,n))/n
    ev,U=np.linalg.eigh(proj@A@proj)
    H=np.rint(q*U[:,ev>1.e-8]*np.sqrt(ev[ev>1.e-8])).astype(np.int64)
    H2=H@H.T; base=q*q*A-H2
    T=I[:,:-1]-I[:,-1,None]
    e=1
    while not pd(T.T@(e*I-base)@T):e*=2
    D=base-e*I
    target=(threshold.numerator*(B*q)**2)//threshold.denominator
    # Since x_i<1/4, each projection lies between the means of its four
    # smallest and four largest coefficients, rounded OUTWARDS.
    sH=np.sort(H,axis=0)
    lo=sH[:4].sum(0)//4; hi=-((-sH[-4:].sum(0))//4)
    stack=[(lo,hi,[roundw(one/n,B)])]; nodes=leaves=0
    while stack and time.monotonic()<deadline and nodes<2500:
        l,u,ys=stack.pop();nodes+=1
        rows=[*P,*(H.T-l[:,None]),*(u[:,None]-H.T)]
        cut=len(rows); closed=False
        for it in range(12):
            def tangent(y):
                return (2*B*(D@y)-int(y@D@y)
                        + B*B*(H@(l+u)-int(l@u)+(e+3)//4)-target)
            R=np.array(rows+[tangent(y) for y in ys],dtype=np.int64)
            strong=np.r_[np.ones(len(P),bool),np.zeros(cut-len(P),bool),np.ones(len(ys),bool)]
            sc=np.maximum(1,abs(R).max(1))
            lp=linprog(np.r_[np.zeros(n),-1.],A_ub=np.c_[-R/sc[:,None],np.ones(len(R))],
                       b_ub=np.zeros(len(R)),A_eq=[np.r_[one,0]],b_eq=[1.],
                       bounds=[(0,None)]*n+[(None,None)],method="highs-ds")
            assert lp.success,lp.message
            x=lp.x[:-1]; t=lp.x[-1]
            if t<=1.e-8 and dual(R,sc,np.maximum(0,-lp.ineqlin.marginals),strong):
                closed=True;leaves+=1;break
            y=roundw(x,B)
            if any(np.array_equal(y,b) for b in ys):break
            if (tangent(y)/max(1,max(abs(tangent(y)))))@x>=t-1.e-8:break
            ys=ys+[y]
        if closed:continue
        widths=u-l
        z=H.T@x
        if not len(widths) or widths.max()<2:
            stack.append((l,u,ys));break
        j=int(np.argmax(np.where(widths>=2,(z-l)*(u-z)+.015*widths**2,-1)))
        k=int(np.clip(np.rint(z[j]),l[j]+1,u[j]-1))
        l2=l.copy();l2[j]=k;u2=u.copy();u2[j]=k
        keep=ys[-8:]
        stack.extend([(l2,u,keep),(l,u2,keep)])
    return nodes,leaves,len(stack),H.shape[1],e

start=time.monotonic(); survivors=[];ready=[];closed=[];best=None
for h in hs:
    A=adj(h); k=vector_bound(A); threshold=9*k/(16*(k-1))
    val,w=probe(A,threshold)
    if w is not None and val>threshold:
        survivors.append(h)
        ev=np.linalg.eigvalsh(A*np.sqrt(w[:,None]*w[None,:]))
        F=np.maximum(ev,0)@np.maximum(ev,0)/int(w.sum())**2
        if best is None or F>best[0]:best=(F,h,w,k,val)
    else:ready.append((h,k,threshold,val))
print("all masks probed",len(hs),"exact joint survivors for the constructed k",len(survivors),
      "potential density closures",len(ready),"elapsed",round(time.monotonic()-start,1),flush=True)
if best:
    _,h,w,k,val=best; A=adj(h); N=int(w.sum())
    w=[int(a) for a in w];p=(sp.Matrix(A.tolist())*sp.diag(*w)).charpoly().as_poly()
    roots=p.intervals(eps=sp.Rational(1,10**10))
    low=sum(m*a*a for (a,b),m in roots if a>0)
    high=sum(m*b*b for (a,b),m in roots if b>0)
    omega=max(len(S) for r in range(1,12) for S in combinations(range(n),r)
              if all(A[a,b] for a,b in combinations(S,2)))
    print("joint survivor mask,bags,n,omega,k,density,minimum clip numerator,exact s+/n² outward /10^12",
          h,w,N,omega,k,val,min(16*(N-w[i])*int(A[i]@w)-9*N*N for i in range(n)),
          sp.floor(10**12*low/N**2),sp.ceiling(10**12*high/N**2),flush=True)
    if 16*low>9*N*N:print("VIOLATION",p,roots,low,flush=True)
ready.sort(key=lambda t:float(t[2]-t[3]),reverse=True)
for h,k,th,probeval in ready:
    if time.monotonic()-start>244:break
    A=adj(h); c=tree(A,clip(A),th,min(start+258,time.monotonic()+15))
    if c[2]==0:closed.append(h)
    print("density tree",h,"k",k,"threshold",th,"nodes,exact leaves,pending,curvature rank,slack numerator",c,
          "elapsed",round(time.monotonic()-start,1),flush=True)
print("new exact whole-template closures",len(closed)," ".join(closed),"cumulative",34+len(closed),"/83")
```
