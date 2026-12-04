```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import math, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

# Test a continuous interval all the way to b/a=0, not just small samples.
# Write z=(b/a)^2. For P_j=sum_{l<=j} d^l [z^l]C, the degree-J
# Taylor polynomial at z is a convex combination of P_0,...,P_J:
# weights x^j(1-x) for j<J and x^J for j=J, x=z/d.
J = 17
H = 1 << 48
start = time.monotonic()

def series(fs):
    rows, cols = [], []
    for i,j in fs:
        p,q = (i,j),(-j,i)
        rows.extend([(p,q,i*i+j*j,1),(p,q,i*i+j*j,-1)])
        cols.extend((p,q))
    radius = min([F(1,2)]+[F(v[0]**2,2*v[1]**2) for v in cols])
    coeff = [[] for _ in range(J+1)]
    bound = F(0)
    for p,q,h,sign in rows:
        for v in cols:
            out = [F(0)]*(J+1)
            maj = F(0)
            for w,s in ((p,1),(q,sign)):
                a,b = F(w[1]**2,w[0]**2),F(v[1]**2,v[0]**2)
                fac = F(s*abs(w[0]),h*abs(v[0]))
                c0,c1 = fac*w[0]*v[0],fac*w[1]*v[1]
                # sqrt((1+a*z)/(1+b*z)) solves a first-order polynomial ODE.
                f = [F(1)]
                for l in range(J):
                    f.append((((a-b)/2-l*(a+b))*f[-1]
                              -(l-1)*a*b*(f[-2] if l else 0))/(l+1))
                prev = F(0)
                for l in range(J+1):
                    prev = c0*f[l]+(c1*f[l-1] if l else 0)-prev
                    out[l] += prev
                # On |z|=radius, both reciprocal and square-root factors
                # are bounded by 2, so Cauchy's coefficient bound is rational.
                maj += 4*(abs(c0)+radius*abs(c1))
            for l in range(J+1):
                coeff[l].append(out[l])
            bound = max(bound,maj)
    return coeff,radius,bound

def first_order(fs,d,P):
    # Explicit model for P_1: A_- is always +. Default Bob pair (+,-)
    # in every block; at most one Bob coordinate flips. When coordinate
    # (j,1)/(j,2) flips, set the conditional A_+ means to -/+ cos(2theta_i-2theta_j).
    t = [F(j,i) for i,j in fs]
    co = [(1-v*v)/(1+v*v) for v in t]
    si = [2*v/(1+v*v) for v in t]
    p1 = [d*(1+v*v)/4 for v in t]
    p2 = [d*(1+1/(v*v))/4 for v in t]
    bulk = 1-sum(p1)-sum(p2)
    if bulk <= 0:
        return False
    V = []
    for i in range(len(fs)):
        mu = (1-2*d)*co[i]
        dots = [co[i]*c+si[i]*s for c,s in zip(co,si)]
        if abs(mu-sum((v-u)*h for u,v,h in zip(p1,p2,dots)))>bulk:
            return False
        for pinned in (False,True):
            for u,v,h in zip(p1,p2,dots):
                V.extend((1-2*u,-1+2*v) if pinned else
                         (mu+2*u*h,-mu+2*v*h))
    assert V == P
    return True

def face(k):
    n = 2*k
    S = (1-2*((np.arange(1<<(n-1))[:,None]>>np.arange(n))&1)).astype(np.int8)
    free = (1-2*((np.arange(1<<k)[:,None]>>np.arange(k))&1)).astype(np.int8)
    eq = (S[:,::2]==S[:,1::2])[:,None,:]
    T = np.empty((len(S),len(free),n),np.int8)
    T[:,:,::2] = np.where(eq,S[:,None,::2],free)
    T[:,:,1::2] = np.where(eq,free,S[:,None,::2])
    Z = (S[:,None,:,None]*T[:,:,None,:]).reshape(-1,n*n)
    Q = np.kron(np.eye(k,dtype=int),[[1,1],[1,-1]]).ravel()
    keep = np.ones(n*n,bool)
    keep[(np.arange(k)*2+1)*(n+1)] = False
    E = (Z[:,keep]-Q[keep]/2).T.copy()
    return n,Z,Q,keep,E

def run(fs):
    k = len(fs)
    n,Z,Q,keep,E = face(k)
    F0 = [F(int(q),2) for q in Q]
    coeff,rad,B = series(fs)
    for l,row in enumerate(coeff):
        for j in range(k):
            ix = 2*j*(n+1)
            assert row[ix]+row[ix+1]+row[ix+n]-row[ix+n+1] == (2 if l==0 else 0)
    d = F(1)
    while d > rad/8:
        d /= 2
    for attempt in range(5):
        if time.monotonic()-start>260:
            return
        P = coeff[0].copy()
        certs = []
        reserves = []
        ok = True
        own = 0
        for l in range(1,J+1):
            P = [u+d**l*v for u,v in zip(P,coeff[l])]
            if l==1:
                if not first_order(fs,d,P):
                    ok = False
                    break
                continue
            def reserve(cert):
                mass,point = cert
                err = max(abs(a-b) for a,b in zip(P,point))
                # Tangent sup-norm ball of radius 1/(2 n^2) at the uniform
                # barycenter (minimum nonzero uniform-face covariance >=1/2).
                return 1-mass-2*n*n*err
            alpha = max((reserve(c) for c in certs),default=F(-1))
            if alpha<=0:
                dst = np.array([float(a-b) for a,b in zip(P,F0)])[keep]
                r = linprog(np.ones(len(Z)),A_eq=E,b_eq=dst,bounds=(0,None),
                            method="highs-ds",options={"time_limit":24.,
                            "primal_feasibility_tolerance":1e-10,
                            "dual_feasibility_tolerance":1e-10})
                if not r.success:
                    print("LP stopped",k,l,r.message,flush=True)
                    ok = False
                    break
                w = np.floor(np.maximum(r.x,0)*H).astype(np.int64)
                idx = np.flatnonzero(w)
                mass = F(int(w.sum()),H)
                summed = w[idx]@(2*Z[idx].astype(np.int64)-Q)
                point = [a+F(int(b),2*H) for a,b in zip(F0,summed)]
                certs.append((mass,point))
                alpha = reserve(certs[-1])
                own += 1
            if alpha<=0:
                ok = False
                break
            reserves.append(alpha)
        if ok:
            # Divide the analytic remainder by the weight (z/d)^J of P_J.
            # The resulting perturbation is bounded uniformly for 0<=z<=d.
            tail = B*(d/rad)**(J+1)/(1-d/rad)
            if 2*n*n*tail < reserves[-1]:
                print("EXACT CONTINUOUS LOCAL",k,fs,"0 <= (b/a)^2 <=",d,
                      "degree",J,"LPs",own,
                      "min control reserve >= ",math.floor(min(reserves)*2**48),"/2^48",
                      "endpoint reserve >= ",math.floor(reserves[-1]*2**48),"/2^48",
                      "tail charge <= ",math.ceil(2*n*n*tail*2**48),"/2^48",flush=True)
                return
        print("retry",k,"d",d,"last control",l,"own LPs",own,flush=True)
        d /= 2
    print("uncertified",k,fs,flush=True)

for fs in (
    [(143,24),(55,48),(5,12)],
    [(12,5),(4,3),(21,20),(5,12)],
    [(15,8),(3,2),(4,3),(20,21),(3,4)],
    [(4,3),(15,8),(12,5)],
    [(55,48),(21,20),(20,21),(48,55)],
):
    if time.monotonic()-start>260:
        break
    run(fs)
```
