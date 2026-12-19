```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import base64, json, zlib
from fractions import Fraction as Q
from itertools import product
import numpy as np
from scipy.optimize import minimize

blob = 'c-oDUTMES>3`95NhZD-BdlC1)jdFc8#?b~TSU8!UBuxn+#o#(Qha?^voxZ%;_{c`h)FzH>)W<=iTUYw$^G5ZavawGlCJ2YS!$jW6e9~wv%Qo|!tt)-+yv4d7XyIKVa&b&$LfeFCZwbFy_Ma8D%q<P`t%JB0>4ha6a>8ZYrKMjSmvVIbGSp$V$KHwhi(oBX)iJqD*$rQQMKoNuQ8sI3u&h+eMK;GVWH$Ev08{Jr&j'
reps = json.loads(zlib.decompress(base64.b85decode(blob)))
R = np.array(sorted(v for v in product((-1,0,1), repeat=4)
                    if sum(x != 0 for x in v) in (2,4)
                    and next(x for x in v if x) == 1), dtype=np.int64)
S = np.array([(1,) + t for t in product((-1,1), repeat=3)], dtype=np.int64)
assert len(reps) == 27 and R.shape == (20,4)
rng = np.random.default_rng(20261204)
tilts = np.arctan([1/32, 1/8, 1/3, 2/3, 1])
cap = np.pi/4
N = 112

def normalize(x,y):
    norm = np.hypot(x,y)
    nz = norm > 0
    return (np.divide(x,norm,out=np.ones_like(x),where=nz),
            np.divide(y,norm,out=np.zeros_like(y),where=nz))

def batch_search(M):
    groups = len(tilts)+1
    a = rng.uniform(-np.pi,np.pi,(groups,N,4))
    a[:,:32] = (rng.integers(0,2,(groups,32,4))*np.pi
                + rng.normal(size=(groups,32,4))*np.geomspace(.008,.8,32)[None,:,None])
    a[:,32:64] = (rng.integers(0,4,(groups,32,4))*np.pi/2
                  + rng.normal(0,.15,(groups,32,4)))
    a = a.reshape(-1,4)
    X,Y = np.cos(a),np.sin(a)
    th = np.r_[np.repeat(tilts,N),np.arctan(10**rng.uniform(-2,0,N))][:,None]
    c,s = np.cos(th),np.sin(th)
    for it in range(260):
        px,py = X @ M,Y @ M
        vx,vy = normalize(c*px,s*py)
        if it % 2 == 0:
            h1 = np.sum(px[-N:]*vx[-N:],axis=1)
            h2 = np.sum(py[-N:]*vy[-N:],axis=1)
            th[-N:,0] = np.clip(np.arctan2(h2,h1),0,cap)
            c[-N:],s[-N:] = np.cos(th[-N:]),np.sin(th[-N:])
        X,Y = normalize(c*(vx @ M.T),s*(vy @ M.T))
    scores = np.hypot(c*(X @ M),s*(Y @ M)).sum(axis=1)
    return (np.arctan2(Y,X).reshape(groups,N,4),
            th.reshape(groups,N),scores.reshape(groups,N))

def objective(a,th,M):
    x,y = np.cos(a),np.sin(a)
    c,s = np.cos(th),np.sin(th)
    px,py = x @ M,y @ M
    vx,vy = normalize(c*px,s*py)
    f = np.hypot(c*px,s*py).sum()
    da = -y*c*(M @ vx) + x*s*(M @ vy)
    dt = np.dot(vy,c*py) - np.dot(vx,s*px)
    return f,da,dt

def fixed(z,th,M):
    f,da,_ = objective(z,th,M)
    return -f,-da

def free(z,M):
    f,da,dt = objective(z[:4],z[4],M)
    return -f,-np.r_[da,dt]

def rational_circle(x,y,K):
    flip = -1 if x < 0 else 1
    q = Q(round(K*flip*y/(1+flip*x)),K)
    return flip*(1-q*q)/(1+q*q), flip*2*q/(1+q*q)

def certify(B,den,a,th):
    x,y = np.cos(a),np.sin(a)
    vx,vy = normalize(np.cos(th)*(x@B),np.sin(th)*(y@B))
    beta = Q(int(abs(S@B).sum(axis=1).max()),den)
    for power in (8,14,22,32,44,52):
        K = 1 << power
        U = [rational_circle(p,q,K) for p,q in zip(x,y)]
        V = [rational_circle(p,q,K) for p,q in zip(vx,vy)]
        assert all(p*p+q*q == 1 for p,q in U+V)
        H = [[sum(Q(int(B[i,j]),den)*U[i][k]*V[j][l]
                  for i in range(4) for j in range(len(V)))
              for l in range(2)] for k in range(2)]
        f2 = sum(t*t for row in H for t in row)
        if f2 > beta*beta:
            print("EXACT VIOLATION: M =",B.tolist(),"/",den)
            print("U =",[[str(t) for t in row] for row in U])
            print("V =",[[str(t) for t in row] for row in V])
            print("H =",[[str(t) for t in row] for row in H])
            print("F^2 =",f2,"beta =",beta,"gap^2-comparison =",f2-beta*beta,flush=True)
            return True
    return False

opts = dict(maxiter=240,ftol=1e-15,gtol=2e-11,maxls=40)
print("Fixed singular-value ratios: 1/32,1/8,1/3,2/3,1. Scores normalized by exact beta.",flush=True)
nrep = ncert = 0
for rid,(den,w) in enumerate(reps):
    I = np.flatnonzero(w)
    if len(I)<4:
        continue
    nrep += 1
    B = R[I].T * np.array(w,dtype=np.int64)[I]
    classical = abs(S@B).sum(axis=1)
    assert classical.max() == den
    # An exact rank-one equality is available for every representative.
    signs = S[np.argmax(classical)]
    bob_signs = np.where(signs@B >= 0,1,-1)
    assert signs@B@bob_signs == den
    M = B.astype(float)/den
    angles,theta,scores = batch_search(M)
    best = (1.,np.where(signs>0,0.,np.pi),0.)
    profile = []
    certified = False
    for g in range(len(tilts)+1):
        ids = np.unique(np.r_[np.argsort(scores[g])[-6:],
                              rng.choice(N,5,replace=False)])
        top = float(scores[g].max())
        for j in ids:
            a,th = angles[g,j].copy(),theta[g,j]
            if g < len(tilts):
                opt = minimize(fixed,a,args=(th,M),jac=True,
                               method="L-BFGS-B",options=opts)
                if -opt.fun >= scores[g,j]:
                    a = opt.x
                top = max(top,-opt.fun)
            f = objective(a,th,M)[0]
            if f > best[0]:
                best = (f,a.copy(),th)
            opt = minimize(free,np.r_[a,th],args=(M,),jac=True,
                           method="L-BFGS-B",
                           bounds=[(None,None)]*4+[(0,cap)],options=opts)
            if -opt.fun > best[0]:
                best = (-opt.fun,opt.x[:4].copy(),opt.x[4])
        if g < len(tilts):
            profile.append(round(top,12))
        if best[0]>1+1e-12 and not certified:
            certified = certify(B,den,best[1],best[2])
    ncert += certified
    print("id",rid,"ray:weight",[(int(i),w[i]) for i in I],"/",den,
          "fixed",profile,"free","%.15f"%best[0],
          "best_tan","%.9g"%np.tan(best[2]),flush=True)
print("Representatives searched:",nrep,"with exact strict certificate:",ncert)
```
