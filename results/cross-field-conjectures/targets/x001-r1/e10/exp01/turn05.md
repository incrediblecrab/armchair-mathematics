```python
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"

import math, itertools
from fractions import Fraction as F
import numpy as np
from scipy.optimize import minimize
from scipy.stats import qmc

D = np.array([
    [0,0,0,2,0,-2], [0,0,0,0,-2,-2], [2,0,-1,-1,0,2],
    [2,-2,-1,0,2,-1], [0,0,1,1,-1,-1], [0,2,1,-2,-1,0]
], dtype=np.int64)
Q = np.kron(np.eye(3,dtype=np.int64), [[1,1],[1,-1]])
S = 1-2*((np.arange(32)[:,None] >> np.arange(6)) & 1)
def classical(M):
    return int(np.abs(S@M).sum(axis=1).max())
f = S@D
eq = S[:,::2] == S[:,1::2]
gamma = int(np.where(eq, S[:,::2]*f[:,::2]+abs(f[:,1::2]),
                         S[:,::2]*f[:,1::2]+abs(f[:,::2])).sum(axis=1).max())
assert gamma == 6
# Minimal nonnegative integer lift giving the advertised face maximum.
K = next(k for k in range(1+int(abs(D).sum())) if classical(D+k*Q)==gamma+6*k)
M = D+K*Q
beta = classical(M)
print("gamma",gamma,"minimal integer K",K,"classical bound of lift",beta,flush=True)

def settings(th, ratio, eps):
    p = np.stack((np.cos(th), np.sin(th)),axis=-1)
    q = np.stack((-p[...,1],p[...,0]),axis=-1)*eps[:,None]
    W = np.array([1.,ratio])/np.hypot(1.,ratio)
    wp,wq = W*p,W*q
    c = np.sqrt((wp**2).sum(axis=-1,keepdims=True))
    d = np.sqrt((wq**2).sum(axis=-1,keepdims=True))
    vp,vq = wp/c,wq/d
    U = np.stack((c*p+d*q,c*p-d*q),axis=-2).reshape(th.shape[:-1]+(6,2))
    V = np.stack((vp,vq),axis=-2).reshape(U.shape)
    return U,V,W

def value(th,ratio,eps,obj):
    U,V,W = settings(th,ratio,eps)
    if obj=="face":
        return np.sum((D@V)*(U*W),axis=(-1,-2))
    H = U.swapaxes(-1,-2)@(M@V)
    return (H**2).sum(axis=(-1,-2))

def scalar(th,ratio,eps,obj):
    # Bilinear, not sesquilinear, extension for complex-step differentiation.
    z = np.broadcast_to(th.astype(complex),(4,3)).copy()
    z[1:] += 1j*1e-19*np.eye(3)
    y = value(z,ratio,eps,obj)
    return -float(y[0].real),-y[1:].imag/1e-19

def rat_frame(th):
    # Rational points on the circle, including the back semicircle.
    flip = -1 if np.cos(th)<0 else 1
    t = F(float(flip*np.sin(th)/(1+flip*np.cos(th)))).limit_denominator(30000)
    i,j = t.denominator**2-t.numerator**2, 2*t.denominator*t.numerator
    return (flip*i,flip*j)

H0 = 1<<68
def bounds(A,B,frames,eps):
    g=A*A+B*B
    rows,cols=[],[]
    for (i,j),e in zip(frames,eps):
        e=int(e)
        p,q=(i,j),(-e*j,e*i)
        h=i*i+j*j
        x,y=A*A*i*i+B*B*j*j,A*A*j*j+B*B*i*i
        for sign in (1,-1):
            rows.append((p,q,h,x,y,sign))
        cols.extend(((p,x),(q,y)))
    def sq(n,d):
        t=math.isqrt(H0*H0*n//d)
        return F(t,H0),F(t+int(t*t*d!=H0*H0*n),H0)
    def term(coeff,n,d):
        a,b=sq(n,d)
        return min(coeff*a,coeff*b),max(coeff*a,coeff*b)
    proj=[F(0),F(0)]
    ham=[[[F(0),F(0)] for _ in range(2)] for _ in range(2)]
    for i,(p,q,h,x,y,sg) in enumerate(rows):
        for j,(v,z) in enumerate(cols):
            for w,s,rad in ((p,1,x),(q,sg,y)):
                if D[i,j]:
                    coeff=F(int(D[i,j])*s*(A*A*w[0]*v[0]+B*B*w[1]*v[1]),h*g)
                    a,b=term(coeff,rad,z)
                    proj[0]+=a; proj[1]+=b
                if M[i,j]:
                    for l,m in itertools.product(range(2),repeat=2):
                        coeff=F(int(M[i,j])*s*w[l]*v[m]*(A,B)[m],h)
                        a,b=term(coeff,rad,z*g)
                        ham[l][m][0]+=a; ham[l][m][1]+=b
    hmin=sum(0 if a<=0<=b else min(a*a,b*b) for row in ham for a,b in row)
    hmax=sum(max(a*a,b*b) for row in ham for a,b in row)
    return proj,(hmin,hmax)

def compact(a,b,scale=10**12):
    return math.floor(a*scale),math.ceil(b*scale)

# Optimize the observed non-elementary cut itself, not the much more
# frequently active entry/CHSH cuts. Each independent frame reflection is
# included, modulo simultaneous reflection of the whole plane.
angles=2*np.pi*qmc.Sobol(3,scramble=True,seed=5064).random_base2(12)-np.pi
orig=np.arctan2([24,48,12],[143,55,5])
for A,B in [(8,7),(4,3),(2,1),(4,1),(8,1),(16,1),(32,1),(128,1)]:
    result={}
    for obj in ("face","norm"):
        best=(-np.inf,None,None)
        for e1,e2 in itertools.product((1,-1),repeat=2):
            eps=np.array([1,e1,e2])
            y=value(angles,B/A,eps,obj)
            order=np.argsort(-y)
            seeds=[orig.copy()]
            for j in order:
                t=angles[j]
                if all(np.linalg.norm(np.sin((t-s)/2))>.43 for s in seeds):
                    seeds.append(t)
                if len(seeds)==11:
                    break
            for seed in seeds:
                r=minimize(scalar,seed,args=(B/A,eps,obj),jac=True,
                           method="BFGS",options={"maxiter":120,"gtol":1e-10})
                if np.isfinite(r.fun) and -r.fun>best[0]:
                    best=-r.fun,r.x,eps
        _,th,eps=best
        fs=[rat_frame(t) for t in th]
        proj,hn=bounds(A,B,fs,eps)
        if proj[0]>gamma or hn[0]>beta**2:
            assert hn[0]>beta**2
            print("EXACT VIOLATION",A,B,fs,eps.tolist(),"M",M.tolist(),
                  "beta",beta,"squared norm algebraic via the given rows; interval",hn,flush=True)
            raise SystemExit
        gap=(gamma-proj[1],gamma-proj[0]) if obj=="face" else (beta**2-hn[1],beta**2-hn[0])
        result[obj]=compact(*gap)
        if A==8 and B==7:
            print("optimizer geometry",obj,np.round(th%(2*np.pi),7),eps.tolist(),flush=True)
    print("A,B",A,B,"certified deficits at rationalized best configurations, units 1e-12",
          result,flush=True)
```
