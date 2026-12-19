```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import base64, json, zlib
from itertools import product
import numpy as np

blob = 'c-oDUTMES>3`95NhZD-BdlC1)jdFc8#?b~TSU8!UBuxn+#o#(Qha?^voxZ%;_{c`h)FzH>)W<=iTUYw$^G5ZavawGlCJ2YS!$jW6e9~wv%Qo|!tt)-+yv4d7XyIKVa&b&$LfeFCZwbFy_Ma8D%q<P`t%JB0>4ha6a>8ZYrKMjSmvVIbGSp$V$KHwhi(oBX)iJqD*$rQQMKoNuQ8sI3u&h+eMK;GVWH$Ev08{Jr&j'
reps = json.loads(zlib.decompress(base64.b85decode(blob)))
R = np.array(sorted(v for v in product((-1,0,1), repeat=4)
                    if sum(x != 0 for x in v) in (2,4)
                    and next(x for x in v if x) == 1), dtype=np.int64)
S = np.array([(1,)+v for v in product((-1,1), repeat=3)], dtype=np.int64)

# Certify a continuum, not just the previously sampled tilts.
# t >= 1/8 iff Q=WW^T=(I+[[q1,q2],[q2,-q1]])/2 has |q| <= 63/65.
p, b = 63, 65
rho = p/b
target_num, target_den = 99999, 100000
N, d, K = 96, 32768, 262144
scale = 2*K*d*d

# First Alice vector is exactly (1,0) by rotating Q along with Alice.
# Each other vector is in this rational outer polygon. The objective
# is separately convex in those vectors for fixed Q.
ang = 2*np.pi*np.arange(N)/N
P = np.rint((d/np.cos(np.pi/N)+1)*np.stack((np.cos(ang),np.sin(ang)),1)).astype(np.int64)
for j in range(N):
    x,y = map(int,P[j])
    xx,yy = map(int,P[(j+1)%N])
    dx,dy = xx-x,yy-y
    cross = x*yy-y*xx
    assert cross > 0 and cross**2 >= d*d*(dx*dx+dy*dy)
    assert np.all(dx*(P[:,1]-y)-dy*(P[:,0]-x) >= 0)
    assert tuple(P[-j%N]) == (x,-y)
assert np.max(abs(P)) < 1.001*d
pairs = np.array(list(product(range(N), repeat=2)))
xy = np.empty((len(pairs),4,2),dtype=np.int64)
xy[:,0,:] = (d,0)
xy[:,2:,:] = P[pairs]
print("Exact outer polygon:",N,"vertices; containment and reflection checked.",
      "Testing t in [1/8,1], target",f"{target_num}/{target_den}",flush=True)

def certify_slice(X,Y,w,den):
    # X,Y are integer numerators of the two coordinates of each ray sum.
    T = X*X+Y*Y
    A = X*X-Y*Y
    B = 2*X*Y
    nz = T != 0
    mxy = np.maximum(abs(X),abs(Y))
    Tf,Af,Bf = [v.astype(float)/(2*d*d) for v in (T,A,B)]
    qx = np.zeros(len(T))
    qy = np.zeros(len(T))
    limit = (scale*den*target_num)//target_den
    orig = np.arange(len(T))
    for it in range(32):
        L = Tf+qx[:,None]*Af+qy[:,None]*Bf
        norm = np.sqrt(np.where(nz,L,1.))
        # Numerical choices of tangent slopes; acceptance below is integer-only.
        h = np.maximum(1,np.rint(K/(2*norm)).astype(np.int64))
        h[~nz] = 0
        # Together with max |X|,|Y| < 4.01d and sum(w)<=16 this
        # bounds every subsequent int64 product and sum below 2^63.
        assert np.all(h*mxy <= 5*K*d+mxy)
        h4 = np.maximum(1,4*h)
        intercept = np.where(nz,(K*K+h4-1)//h4,0)
        hw = h*w
        # For L_j >= 0, K*L_j <= h_j*L_j^2 + ceil(K^2/(4*h_j)).
        # Maximize the resulting affine function of q over its disk.
        constant = (hw*T).sum(axis=1) + (2*d*d)*(intercept@w)
        gx = (hw*A).sum(axis=1)
        gy = (hw*B).sum(axis=1)
        rem = limit-constant
        ok = np.fromiter((c >= 0 and (b*c)**2 >= p*p*(a*a+e*e)
                         for c,a,e in zip(rem.tolist(),gx.tolist(),gy.tolist())),
                         bool,count=len(rem))
        if ok.all():
            return [],it+1
        keep = ~ok
        orig,T,A,B,nz,mxy,Tf,Af,Bf,qx,qy,L,norm = (
            v[keep] for v in (orig,T,A,B,nz,mxy,Tf,Af,Bf,qx,qy,L,norm))
        # Frank-Wolfe with line search to choose the next tangent.
        ax = ((Af/norm)@w)
        ay = ((Bf/norm)@w)
        gg = np.maximum(np.hypot(ax,ay),1e-100)
        dx,dy = rho*ax/gg-qx,rho*ay/gg-qy
        D = dx[:,None]*Af+dy[:,None]*Bf
        def deriv(z):
            return (D/np.sqrt(np.where(nz,np.maximum(L+z[:,None]*D,1e-100),1.)))@w
        step = np.ones(len(D))
        interior = deriv(step)<0
        if interior.any():
            lo,hi = np.zeros(len(D)),step.copy()
            for _ in range(12):
                mid = (lo+hi)/2
                move = deriv(mid)>0
                lo = np.where(move,mid,lo)
                hi = np.where(move,hi,mid)
            step[interior] = ((lo+hi)/2)[interior]
        qx += step*dx
        qy += step*dy
    return orig.tolist(),32

total = bad = 0
for rid,(den,ww) in enumerate(reps):
    I = np.flatnonzero(ww)
    if len(I)<4:
        continue
    H = R[I].T
    w = np.array(ww,dtype=np.int64)[I]
    assert sum(map(int,w)) <= 16 and max(abs(S@H)@w)==den
    unresolved,worst_pass = [],0
    for j in range(N//2+1):
        xy[:,1] = P[j]
        X,Y = xy[:,:,0]@H,xy[:,:,1]@H
        failed,npass = certify_slice(X,Y,w,den)
        unresolved.extend((j,*map(int,pairs[idx])) for idx in failed)
        worst_pass = max(worst_pass,npass)
    count = (N//2+1)*N*N
    total += count
    bad += len(unresolved)
    print("id",rid,"certified",count-len(unresolved),"/",count,
          "passes",worst_pass,"first unresolved",unresolved[:2],flush=True)
print("Exact disk-and-polygon certificates:",total-bad,"of",total,
      "unresolved",bad,flush=True)
```
