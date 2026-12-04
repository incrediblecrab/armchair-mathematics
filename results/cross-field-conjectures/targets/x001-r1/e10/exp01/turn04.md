```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import itertools, math, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

# Compare the first boundary of the true planted face with the first
# entry or CHSH boundary, along the same ray from the face barycenter.
H = 1 << 46
rng = np.random.default_rng(411027)
start = time.monotonic()

def geometry(k):
    n = 2*k
    s = 1-2*((np.arange(1 << (n-1))[:,None] >> np.arange(n)) & 1)
    f = 1-2*((np.arange(1 << k)[:,None] >> np.arange(k)) & 1)
    eq = s[:,::2] == s[:,1::2]
    t = np.empty((len(s),len(f),n), np.int8)
    t[:,:,::2] = np.where(eq[:,None,:],s[:,None,::2],f)
    t[:,:,1::2] = np.where(eq[:,None,:],f,s[:,None,::2])
    Z = (s[:,None,:,None]*t[:,:,None,:]).reshape(-1,n*n).astype(np.int8)
    Q = np.kron(np.eye(k,dtype=int),[[1,1],[1,-1]]).ravel()
    keep = np.ones(n*n,bool)
    keep[(2*np.arange(k)+1)*(n+1)] = False
    X = (Z[:,keep]-Q[keep]/2).T.copy()
    indices, signs, rhs = [], [], []
    for i in range(n*n):
        for a in (-1,1):
            indices.append([i,0,0,0])
            signs.append([a,0,0,0])
            rhs.append(1)
    sg = [v for v in itertools.product((-1,1),repeat=4) if math.prod(v)==-1]
    pairs = list(itertools.combinations(range(n),2))
    for (i,j),(a,b) in itertools.product(pairs,repeat=2):
        for v in sg:
            indices.append([n*i+a,n*i+b,n*j+a,n*j+b])
            signs.append(v)
            rhs.append(2)
    I,T = np.array(indices),np.array(signs)
    cq = np.sum(Q[I]*T,axis=1)
    budget = 2*np.array(rhs)-cq
    assert np.sum(budget==0)==k
    return Z,Q,keep,X,I,T,cq,budget

def target(A,B,fs):
    rows,cols=[],[]
    g=A*A+B*B
    for i,j in fs:
        p,q=(i,j),(-j,i)
        h=i*i+j*j
        x,y=A*A*i*i+B*B*j*j,A*A*j*j+B*B*i*i
        rows.extend([(p,q,h,x,y,1),(p,q,h,x,y,-1)])
        cols.extend([(p,x),(q,y)])
    lo,hi=[],[]
    for p,q,h,x,y,sg in rows:
        for v,z in cols:
            l=u=0
            for w,s,rad in ((p,1,x),(q,sg,y)):
                coef=s*(A*A*w[0]*v[0]+B*B*w[1]*v[1])
                t=math.isqrt(H*H*rad//z)
                a,b=coef*t,coef*(t+int(t*t*z!=H*H*rad))
                l+=min(a,b)
                u+=max(a,b)
            lo.append(l//(h*g))
            hi.append(-((-u)//(h*g)))
    return np.array(lo,np.int64),np.array(hi,np.int64)

def test(A,B,fs,geom):
    Z,Q,keep,X,I,T,cq,budget=geom
    lo,hi=target(A,B,fs)
    C=(lo+hi)/(2*H)
    c=(C-Q/2)[keep]
    E=np.column_stack([-c,X])
    r=linprog(np.r_[-1.,np.zeros(len(Z))],A_eq=E,b_eq=np.zeros(len(c)),
              A_ub=np.r_[0.,np.ones(len(Z))][None,:],b_ub=[1.],
              bounds=(0,None),method="highs-ds",options={
                  "time_limit":10., "primal_feasibility_tolerance":1e-10,
                  "dual_feasibility_tolerance":1e-10})
    if not r.success:
        return None

    # Exact lower bound on the true local radius (uniform-face correction).
    m=np.floor(np.maximum(r.x[1:],0)*H).astype(np.int64)
    if int(m.sum())>H:
        m[m.argmax()]-=int(m.sum())-H
    idx=np.flatnonzero(m)
    zz=m[idx]@(2*Z[idx].astype(np.int64)-Q)
    e=round(H*r.x[0])
    err=max(abs(e*(2*int(b)-H*int(q))-H*int(z))
            for l,h,q,z in zip(lo,hi,Q,zz) for b in (l,h))
    lower=F(e*H,H*H+len(Q)*err)

    # Exact lower bound on where ANY elementary facet can stop the ray.
    up=(np.where(T>0,hi[I],lo[I])*T).sum(axis=1)
    delta=2*up-H*cq
    simple=min(F(H*int(b),int(d)) for b in np.unique(budget) if b>0
               for d in [delta[budget==b].max()] if d>0)

    D=np.zeros(len(Q))
    D[keep]=r.eqlin.marginals
    dn=max(abs(D))
    scaled=D/dn
    nz=abs(scaled[abs(scaled)>1e-7])
    trial=[np.rint(scaled*den/min(nz)) for den in (1,2,3,4,6,12)]
    trial.extend(np.rint(scaled*den) for den in (1024,1<<20))
    upper=None
    for j in trial:
        J=j.astype(np.int64)
        gg=math.gcd(*map(int,J))
        if not gg:
            continue
        J//=gg
        gamma=int((Z@J).max())
        cent=F(int(J@Q),2)
        signal=F(sum(int(a)*int(l if a>=0 else h) for a,l,h in zip(J,lo,hi)),H)-cent
        if signal<=0:
            continue
        ub=(gamma-cent)/signal
        if upper is None or ub<upper:
            upper=ub
            best=(J.copy(),gamma)
    assert upper is not None and lower<=upper
    return lower,upper,simple,best

dirs={(1,0)}
for v in range(2,15):
    for u in range(1,v):
        if math.gcd(u,v)==1:
            i,j=v*v-u*u,2*u*v
            g=math.gcd(i,j)
            dirs.add((i//g,j//g))
dirs=sorted(dirs,key=lambda d:F(d[1],d[0]))
spec=[(4,3),(8,7),(2,1),(3,1),(5,1),(8,1),(16,1),(32,1),(17,12),(7,3)]
for k,ns in [(3,180),(4,84),(5,10)]:
    if time.monotonic()-start>258:
        break
    geom=geometry(k)
    count=local=nonbasic=stops=0
    best=None
    for rep in range(ns):
        if time.monotonic()-start>258:
            break
        A,B=spec[rep%len(spec)]
        if rep%4==0:
            first=int(rng.integers(len(dirs)-2*k))
            ix=first+rng.choice(2*k,k,replace=False)
        elif rep%4==1:
            ix=rng.choice(len(dirs),k-1,replace=False)
            ix=np.r_[0,1+np.asarray(ix)%(len(dirs)-1)]
            if len(set(ix))!=k:
                continue
        else:
            ix=rng.choice(len(dirs),k,replace=False)
        fs=[dirs[int(i)] for i in sorted(ix)]
        out=test(A,B,fs,geom)
        if out is None:
            stops+=1
            continue
        lower,upper,simple,(J,gamma)=out
        count+=1
        local+=int(lower>=1)
        if upper<1:
            print("EXACT VIOLATION",k,A,B,fs,"gamma",gamma,
                  "true radius <=",upper,"D",J.reshape(2*k,2*k).tolist(),flush=True)
            raise SystemExit
        if upper<simple and simple>1:
            nonbasic+=1
            score=(simple-upper)/(simple-1)
            if best is None or score>best[0]:
                best=(score,A,B,fs,lower,upper,simple,J.copy(),gamma)
    print("k",k,"solved",count,"exact local",local,
          "exact non-elementary radial cuts",nonbasic,"LP stops",stops,flush=True)
    if best:
        score,A,B,fs,lower,upper,simple,J,gamma=best
        print("STRONGEST",k,(A,B),fs,"fraction of elementary extrapolation removed >=",
              math.floor(score*10**6),"/1000000","true radius bounds",lower,upper,
              "elementary radius >=",simple,"gamma",gamma,
              "D",J.reshape(2*k,2*k).tolist(),flush=True)
```
