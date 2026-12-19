```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import itertools as it
import math, time
from fractions import Fraction as Fr
from collections import Counter
import numpy as np
from scipy.optimize import minimize

C = np.array([[-1,1,4],[4,-1,1],[1,4,-1]])
K = np.array([[-3,5,17],[17,-3,5],[5,17,-3]])
assert np.array_equal(C.T @ K, 76*np.eye(3))
vs = [v for v in it.product(range(-3,4), repeat=3)
      if v > (0,0,0) and sum(x*x for x in v) <= 14]
G = np.array([v for v in vs if v[0]%2 == v[1]%2 == v[2]%2])
F = np.array([v for v in vs if sum(v)%2 == 0])
I = np.eye(3)

def skew(v):
    x,y,z = v
    return np.array([[0,-z,y],[z,0,-x],[-y,x,0]])

sk = np.array([skew(e) for e in I])
def rotation(t):
    h = 1 + t@t
    R = ((2-h)*I + 2*(np.outer(t,t)+skew(t)))/h
    dR = 2*(sk + I[:,:,None]*t[None,None,:] + t[None,:,None]*I[:,None,:]
            - t[:,None,None]*(I+R))/h
    return R, dR

# The optimizer only proposes parameters. Both systoles and every reported
# comparison are recomputed by integer enumeration, including all 29+67 pairs.
def optimize(start):
    last = None
    def evaluate(u):
        nonlocal last
        if last is not None and np.array_equal(u,last[0]):
            return last[1:]
        R,dR = rotation(u[:3])
        d = np.r_[u[3:5],1.]
        out, jac = [], []
        for dual, (A,H,s,ds) in enumerate(((C/12,G,d,np.ones(2)),
                                             (K/38,F,1/d,-1/d[:2]**2))):
            Y = (H*s)@A.T
            X = Y@R.T
            sig = np.sign(X)
            out.append(np.abs(X).sum(1)-u[5+dual])
            J = np.zeros((len(H),7))
            J[:,:3] = np.einsum("ni,kij,nj->nk",sig,dR,Y)
            J[:,3:5] = (sig@(R@A)[:,:2])*H[:,:2]*ds
            J[:,5+dual] = -1
            jac.append(J)
        last = u.copy(), np.concatenate(out), np.vstack(jac)
        return last[1:]
    def obj(u):
        return -u[5]*u[6], np.r_[np.zeros(5),-u[6],-u[5]]
    start = np.r_[start,0.,0.]
    vals = evaluate(start)[0]
    start[5:] = [vals[:len(G)].min(),vals[len(G):].min()]
    res = minimize(obj, start, jac=True, method="SLSQP",
                   bounds=[(-.57,.57)]*3+[(.49,1)]*2+[(.12,2.4)]*2,
                   constraints=[dict(type="ineq",fun=lambda u:evaluate(u)[0],
                                     jac=lambda u:evaluate(u)[1])],
                   options=dict(ftol=2e-13,maxiter=85))
    return res.x[:5]

def exact(par, maxden):
    x,y,z,a,b = (Fr(float(t)).limit_denominator(maxden) for t in par)
    s = math.lcm(x.denominator,y.denominator,z.denominator)
    x,y,z = (int(t*s) for t in (x,y,z))
    h = s*s+x*x+y*y+z*z
    M = np.array([[s*s+x*x-y*y-z*z,2*(x*y-s*z),2*(x*z+s*y)],
                  [2*(x*y+s*z),s*s-x*x+y*y-z*z,2*(y*z-s*x)],
                  [2*(x*z-s*y),2*(y*z+s*x),s*s-x*x-y*y+z*z]],dtype=object)
    T = math.lcm(a.denominator,b.denominator)
    i,j = int(a*T), int(b*T)
    p = abs(((M@C)*[i,j,T])@G.T).sum(0)
    f = abs(((M@K)*[T*j,T*i,i*j])@F.T).sum(0)
    P = Fr(int(min(p)),h*T)
    Q = Fr(int(min(f)),h*76*i*j)
    return (P*Q/2, a,b,(s,x,y,z),P,Q,tuple(G[p.argmin()]),tuple(F[f.argmin()]))

rng = np.random.default_rng(20261204)
starts = [np.array([0,0,0,1,1]),np.array([-3/9,-2/9,-2/9,5/6,7/8])]
for _ in range(900):
    t = rng.uniform(-.415,.415,3)
    if abs(t).sum() <= 1:
        starts.append(np.r_[t,rng.uniform(.49,1,2)])
hist = Counter()
best = {}
above = 0
clock = time.monotonic()
for n,start in enumerate(starts,1):
    par = optimize(start)
    cert = max((exact(par,d) for d in (128,65536)), key=lambda r:r[0])
    score,a,b,q,P,Q,z,w = cert
    above += score>3
    hist[round(float(score),5)] += 1
    for cat,valid in (("all",True), ("unequal",len({a,b,Fr(1)})==3),
                      ("separated", min(abs(a-b),abs(1-a),abs(1-b))>=Fr(1,100)),
                      ("stretch ratio >=4/3",min(a,b)<=Fr(3,4))):
        if valid and (cat not in best or score>best[cat][0]):
            best[cat] = cert
    if score>3 or time.monotonic()-clock>205:
        break
print("rationalized optimizer endpoints:",n,"above 3:",above)
print("top endpoint score clusters (rounded only for grouping):", sorted(hist.items(),reverse=True)[:22])
for cat,rec in best.items():
    print(cat, "score,a,b,q,P,Q,z,w =", *(str(t) for t in rec))
```
