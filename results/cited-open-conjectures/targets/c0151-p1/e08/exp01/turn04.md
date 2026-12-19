```python
import os
for k in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[k] = "1"
import numpy as np
import networkx as nx
from scipy.optimize import minimize
from fractions import Fraction as F

codes = ['I@UR|zeyW','IKNJlnYyW','IIe`}nj~?','I?LTMRo~w','I?LT]^u}W','IGL\\mrrzo','I@T|]ni{W','IKLT]Zr~?','IFHL]Zu}O','I@VfVe}vO','IHUuS~k{_','IB]leZRx_','I@R|uvi{W','I@VdUf|~_','I@Y]nfl}_','I@UmfZr~_','I@UmfVt~_','I@Um~Zr~?','I@UmfNx~_','I@UmfF|~_','I@U^F^u}_']
seeds = [
[0,194,0,287,194,369,664,0,289,0],[238,0,239,325,0,0,326,683,0,187],
[664,0,0,0,288,288,0,194,194,369],[193,144,0,144,0,370,288,0,193,665],
[0,288,0,0,288,194,194,664,0,369],[288,0,0,0,193,288,370,194,0,664],
[238,0,325,0,0,238,683,186,326,1],[259,284,273,0,0,0,259,272,651,0],
[11,183,369,287,289,0,0,194,0,664],[0,0,288,664,194,0,0,369,194,289],
[0,651,260,0,272,0,283,0,260,272],[239,0,239,0,325,683,0,325,0,186],
[0,194,369,288,0,0,0,194,289,664],[326,0,186,238,0,238,0,326,683,0],
[0,194,289,369,0,0,288,664,194,0],[369,0,0,193,193,288,288,0,0,665],
[369,0,0,193,193,288,288,0,0,665],[239,0,0,325,239,186,683,0,326,0],
[187,0,0,325,325,239,239,0,0,683],[325,186,0,0,238,326,0,238,683,0],
[0,0,194,664,369,288,0,0,194,289]]
rng = np.random.default_rng(451208)
def deletion_data(A):
    row = [sum(1<<int(j) for j in np.flatnonzero(r)) for r in A]
    ind = [s for s in range(1024) if not any((s>>i)&1 and row[i]&s for i in range(10))]
    col = {s|t for s in {a|b for a in ind for b in ind} for t in ind}
    cuts = [1023^s for s in col if not any((s|(1<<i)) in col for i in range(10) if not s>>i&1)]
    ci = [d for d in ind if 1023^d in col]
    C = []
    for d in cuts+ci:
        h = np.array([d>>i&1 for i in range(10)])
        C.append(A*np.maximum.outer(h,h))
    return np.array(C), len(cuts)
def spectral(A,w):
    z=np.sqrt(w)
    x,Q=np.linalg.eigh(A*np.outer(z,z))
    a=x[:-1]
    u0=max(0.,-sum(a**3)/sum(a**4))
    uv=np.linalg.lstsq(np.column_stack((a*a,a**3)),-a,rcond=1e-13)[0]
    u,v=uv if min(uv)>=0 else (u0,0.)
    f=1+u*a+v*a*a
    U=x[-1]**2+sum((a*f)**2)
    grad=(Q**2@np.r_[2*a*a*f*(1+2*u*a+3*v*a*a),2*x[-1]**2])/w
    return U,grad,u,v
def exact(A,C,h,w,u,v):
    A=A.astype(int).astype(object)
    C=C.astype(int).astype(object)
    w=np.array([int(t) for t in w],object)
    n=sum(w); M=A*w; m=(w@M).sum()//2
    e=np.array([w@T@w//2 for T in C],object)
    D=4*n*n-12*m-6*e
    if max(D[:h])>=0 or (len(D)>h and max(4*n*n*D[h:]+81*e[h:]**2)>=0):
        return None
    y=np.ones(10,dtype=object)
    for _ in range(8):
        y=n*y+3*(M@y)
    r=F(int((y*w)@(M@y)),int(n*((y*w)@y)))
    r=F((r*10**10).__floor__(),10**10)
    power=M
    c={}
    for k in range(2,7):
        power=power@M
        c[k]=F(int(power.trace()),int(n**k))
    u,v=F(round(u*1024),1024),F(round(v*1024),1024)
    ub=c[2]+sum(t*(c[k]-r**k) for k,t in zip(range(3,7),(2*u,u*u+2*v,2*u*v,v*v)))
    return ub,(r,u,v),int(max(D[:h])),int(max(4*n*n*D[h:]+81*e[h:]**2)) if len(D)>h else None
total=passed=0
worst=None
for g,code in enumerate(codes):
    A=nx.to_numpy_array(nx.from_graph6_bytes(code.encode()))
    C,h=deletion_data(A)
    def vals(w,jac=False):
        L=C@w; e=(L@w)*.5; a=A@w
        if jac:
            G=-12*a-6*L
            G[h:]+=40.5*e[h:,None]*L[h:]
            return G
        t=4-6*(w@a)-6*e
        t[h:]+=20.25*e[h:]**2
        return t
    base=np.maximum(seeds[g],.6); base/=base.sum()
    best=(-1,None)
    points={}
    for i in range(48):
        floor=[1e-3,1e-4,1e-6][i%3]
        margin=[1e-5,1e-4,1e-3,1e-2][(i//3)%4]
        if i%4==0 or best[1] is None: init=base
        elif i%4==1: init=rng.dirichlet(np.full(10,.55))
        else: init=np.maximum(best[1],floor)*np.exp(rng.normal(0,.55,10))
        init=init/sum(init)
        eq=dict(type="eq",fun=lambda w:w.sum()-1,jac=lambda w:np.ones(10))
        iq=dict(type="ineq",fun=lambda w:-margin-vals(w),jac=lambda w:-vals(w,True))
        def neg(w):
            f,j,_,_=spectral(A,w)
            return -f,-j
        sol=minimize(neg,init,jac=True,bounds=[(floor,1)]*10,
                     constraints=[eq,iq],method="SLSQP",options={"ftol":2e-11,"maxiter":100})
        wi=np.maximum(1,np.rint(sol.x/sol.x.sum()*10**8)).astype(np.int64)
        w=wi/wi.sum()
        if vals(w).max()>=0 or wi.max()<=4*wi.min() or len(set(wi))<4: continue
        U,_,u,v=spectral(A,w)
        points[tuple(wi)]=U,u,v
        if U>best[0]: best=U,w
    local=[]
    for wi,(U,u,v) in points.items():
        cert=exact(A,C,h,wi,u,v)
        if cert is None: continue
        ub,ruv,D,J=cert
        total+=1; passed+=int(ub<F(4,9))
        local.append((U,ub,wi,ruv,D,J))
        if worst is None or U>worst[0]: worst=(U,g,wi,ub,ruv,D,J)
    if local:
        b=max(local,key=lambda p:p[0])
        print(g,"exact residual endpoints",len(local),"largest minU",round(b[0],10),
              "largest rational UB rounded up /10^9",-((-max(a[1] for a in local)*10**9).__floor__()),flush=True)
    else: print(g,"no residual endpoints",flush=True)
print("exact residual endpoints certified below 4/9:",passed,"of",total)
print("highest numerical residual minU and exact certificate:",worst)
```
