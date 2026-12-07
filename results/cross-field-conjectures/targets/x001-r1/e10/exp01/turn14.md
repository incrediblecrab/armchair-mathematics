```python
import os
for env in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[env] = "1"

import math, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

# Different singular limit: keep W anisotropic but fixed and make *all*
# frames coalesce at the axis, from both sides. At x=0 all mixed copies
# of the planted CHSH expressions saturate, not just the planted blocks.
# Certify an entire interval, or extract a separator from a failed control
# and test it against actual correlations (never against the control alone).
start = time.monotonic()
J = 16
H = 1 << 49

def jets(A,B,hs):
    g = A*A+B*B
    C = [[] for _ in range(J+1)]
    R = F(B,2*A)/max(map(abs,hs))
    # On |x|=R all relative changes of the three quadratic denominators
    # and radicands are <=1/4. Each entry is bounded by 8*A/B there.
    major = F(8*A,B)
    for h in hs:
        for e in (1,-1):
            for v in hs:
                for j in (0,1):
                    f = [F(0)]*(J+1)
                    for i in (0,1):
                        ri,rj = (A,B)[i],(A,B)[j]
                        a = F((B,A)[i]**2,ri**2)*h*h
                        b = F((B,A)[j]**2,rj**2)*v*v
                        rt = [F(1)]
                        for m in range(J//2):
                            rt.append((((a-b)/2-m*(a+b))*rt[-1]
                                       -(m-1)*a*b*(rt[-2] if m else 0))/(m+1))
                        if i==j==0:
                            num = (A*A,0,B*B*h*v)
                        elif i==j==1:
                            num = (B*B,0,A*A*h*v)
                        elif i==0:
                            num = (0,-A*A*v+B*B*h,0)
                        else:
                            num = (0,-A*A*h+B*B*v,0)
                        scale = F((1 if i==0 else e)*ri,g*rj)
                        u = []
                        for l in range(J+1):
                            u.append(scale*sum(num[s]*rt[(l-s)//2] for s in range(3)
                                               if s<=l and (l-s)%2==0)
                                     -(h*h*u[l-2] if l>=2 else 0))
                            f[l] += u[-1]
                    for l in range(J+1):
                        C[l].append(f[l])
    return C,R,major

def face(k):
    n = 2*k
    S = (1-2*((np.arange(1<<(n-1))[:,None]>>np.arange(n))&1)).astype(np.int8)
    Fsign = (1-2*((np.arange(1<<k)[:,None]>>np.arange(k))&1)).astype(np.int8)
    eq = (S[:,::2]==S[:,1::2])[:,None,:]
    T = np.empty((len(S),len(Fsign),n),np.int8)
    T[:,:,::2] = np.where(eq,S[:,None,::2],Fsign)
    T[:,:,1::2] = np.where(eq,Fsign,S[:,None,::2])
    Z = (S[:,None,:,None]*T[:,:,None,:]).reshape(-1,n*n)
    Q = np.kron(np.eye(k,dtype=int),[[1,1],[1,-1]]).ravel()
    keep = np.ones(n*n,bool)
    keep[(np.arange(k)*2+1)*(n+1)] = False
    return Z,Q,keep,(Z[:,keep]-Q[keep]/2).T.copy()

def run(A,B,hs,geo):
    k = len(hs)
    n = 2*k
    Z,Q,keep,E = geo
    C,R,major = jets(A,B,hs)
    g = A*A+B*B
    lam = F(B*B,2*g)
    d = F(1)
    slopes = [F(-A*B,g),F(A*B,g),F(B**3,A*g),F(-A**3,B*g)]
    while d>R/8 or d*max(map(abs,hs))*max(map(abs,slopes))>lam:
        d /= 2
    # At x=0 the four CHSH correlation vertices have probabilities
    # (1-q_ij C_ij)/2. Split off mass lam for each of four fair-variable
    # branches, subtracting lam from each vertex (each meets two branches).
    # The unfixed variable in those branches is respectively X,Y,B1,B2.
    # Their new conditional means are d*slopes[t]*h_i/lam. This realizes
    # the entire first Taylor control, including cross-block entries.
    for u in range(n):
        for v in range(n):
            h,t = hs[u//2],hs[v//2]
            i,j = u%2,v%2
            assert C[0][n*u+v] == F((A*A,B*B)[j]*(-1 if i*j else 1),g)
            ca = slopes[i]*h*(-1 if i==0 and j==1 else 1)
            cb = slopes[2+j]*t*(-1 if j==0 and i==1 else 1)
            assert C[1][n*u+v] == ca+cb
    for f0 in C[1:]:
        for i in range(0,n,2):
            assert f0[n*i+i]+f0[n*i+i+1]+f0[n*(i+1)+i]-f0[n*(i+1)+i+1]==0
    for attempt in range(5):
        if time.monotonic()-start>255:
            return
        P = [u+d*v for u,v in zip(C[0],C[1])]
        certs = []
        tail = 2*n*n*major*(d/R)**(J+1)/(1-d/R)
        minimum = F(1)
        for l in range(2,J+1):
            P = [p+d**l*f for p,f in zip(P,C[l])]
            def reserve(cert):
                mass,zz = cert
                return 1-mass-2*n*n*max(abs(p-q) for p,q in zip(P,zz))
            room = max((reserve(cert) for cert in certs),default=F(-1))
            if room<=tail:
                dst = np.array([float(p-F(int(q),2)) for p,q in zip(P,Q)])[keep]
                sol = linprog(np.ones(len(Z)),A_eq=E,b_eq=dst,bounds=(0,None),
                              method="highs-ds",options={"time_limit":12.,
                              "primal_feasibility_tolerance":1e-10,
                              "dual_feasibility_tolerance":1e-10})
                if not sol.success:
                    print("LP stopped",k,A,B,l,sol.message,flush=True)
                    break
                ix = np.flatnonzero(sol.x)
                w = np.floor(H*np.maximum(0,sol.x[ix])).astype(np.int64)
                mass = F(int(w.sum()),H)
                zz = w@(2*Z[ix].astype(np.int64)-Q)
                pt = [F(int(q),2)+F(int(v),2*H) for q,v in zip(Q,zz)]
                certs.append((mass,pt))
                room = reserve(certs[-1])
                if room<=tail and sol.fun>1+1e-9:
                    D = np.zeros(n*n)
                    D[keep] = sol.eqlin.marginals
                    for den in (16,256,1<<16):
                        I = np.rint(D/abs(D).max()*den).astype(np.int64)
                        gamma = int((Z@I).max())
                        for x in (d,d/2,d/4):
                            val = sum(x**m*sum(int(i)*f for i,f in zip(I,row))
                                      for m,row in enumerate(C))
                            err = int(abs(I).sum())*major*(x/R)**(J+1)/(1-x/R)
                            if val-err>gamma:
                                print("EXACT FACE SEPARATOR",A,B,hs,"x",x,
                                      "gamma",gamma,"projected excess >=",val-err,
                                      "D",I.reshape(n,n).tolist(),flush=True)
                                raise SystemExit
            minimum = min(minimum,room)
            if room<=tail:
                break
        else:
            # x/d=t: controls P_m have weights t^m(1-t), and P_J
            # has weight t^J, enough to absorb the Cauchy remainder.
            print("EXACT COALESCENT LOCAL",k,(A,B),"h",list(map(str,hs)),
                  "p_i proportional to (1,h_i*x), 0 <= x <=",d,
                  "LPs",len(certs),"min reserve >=",math.floor(minimum*2**48),
                  "/2^48; remainder charge <=",math.ceil(tail*2**48),"/2^48",flush=True)
            return
        print("uncertified control",k,(A,B),"order",l,"d",d,flush=True)
        d /= 2

for k,lists in [
    (3,[[-1,0,1],[-1,F(1,7),F(1,3)]]),
    (4,[[-1,F(-1,3),0,1],[0,F(4,5),F(9,10),1]]),
    (5,[[-1,F(-1,2),0,F(1,3),1]])]:
    if time.monotonic()-start>255:
        break
    geo = face(k)
    for hs0 in lists:
        for A,B in ((4,3),(12,5),(9,8)):
            if time.monotonic()-start>255:
                break
            run(A,B,list(map(F,hs0)),geo)
```
