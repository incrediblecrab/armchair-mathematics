```python
import os
for env in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[env] = "1"

import math, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

# Joint singular limit not covered by fixing either the frames or W:
# b/a=t and p_i proportional to (1,h_i*t). Parameterize h_i so
# L_i=sqrt(1+h_i^2) is rational; the correlations are analytic in z=t^2.
J, H = 18, 1 << 53
start = time.monotonic()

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
    X = (Z[:,keep]-Q[keep]/2).T.copy()
    return n,Z,Q,keep,X

def prod(a,b):
    return [sum(a[s]*b[l-s] for s in range(max(0,l-len(b)+1),min(len(a),l+1)))
            for l in range(J+1)]

def jets(h,L):
    C = [[] for _ in range(J+1)]
    roots, invs = [],[]
    for u in h:
        for e,arr in ((F(1,2),roots),(F(-1,2),invs)):
            f = [F(0)]*(J+1)
            f[0] = F(1)
            for s in range(2,J+1,2):
                f[s] = f[s-2]*u*u*(e+1-s//2)/(s//2)
            arr.append(f)
    for i,u in enumerate(h):
        for e in (1,-1):
            for j,v in enumerate(h):
                for col in (0,1):
                    if col==0:
                        f = prod([1,0,u*v],roots[i])
                        f[1] -= e*L[i]*u
                        f[2] += e*L[i]*v
                        f = prod(f,invs[j])
                    else:
                        f = prod([-v,u],roots[i])
                        f[1] += e*L[i]*(1+u*v)
                        f = [q/L[j] for q in f]
                    for l in range(J+1):
                        if l:
                            f[l] -= (1+u*u)*f[l-1]
                        if l>=2:
                            f[l] -= u*u*f[l-2]
                        C[l].append(f[l])
    M = max([F(1)]+list(map(abs,h)))
    R = 1/(2*M*M)
    # On |z|=R the reciprocal linear factors are <=2; each square
    # root and reciprocal root is <=2. The numerators give this loose cap.
    return C,R,64*(1+M)**3

def first(C,h,L,d):
    k = len(h)
    # Bulk: all Alice signs and odd Bob coordinates +. Each exceptional
    # event flips exactly one Alice sign and still keeps every B1=+.
    alpha = [u+e*l for u,l in zip(h,L) for e in (1,-1)]
    p = [d*(1+a*a)/4 for a in alpha]
    bulk = 1-sum(p)
    if bulk<=0:
        return False
    means = [[(v*(1-a*a)-2*a)/((1+a*a)*l) for v,l in zip(h,L)] for a in alpha]
    assert all(abs(g)<=1 for row in means for g in row)
    assert all(means[i][i//2]==(-1 if i%2==0 else 1) for i in range(2*k))
    m = [-(1-d)*v/l for v,l in zip(h,L)]
    if any(abs(m[j]-sum(p[i]*means[i][j] for i in range(2*k)))>bulk for j in range(k)):
        return False
    out = [a for i in range(2*k) for j in range(k)
           for a in (1-2*p[i],m[j]-2*p[i]*means[i][j])]
    assert out == [a+d*b for a,b in zip(C[0],C[1])]
    return True

def run(rs,geo):
    h = [(r-1/r)/2 for r in rs]
    L = [(r+1/r)/2 for r in rs]
    n,Z,Q,keep,X = geo
    C,R,cap = jets(h,L)
    for l,row in enumerate(C):
        for i in range(0,n,2):
            ix=i*(n+1)
            assert row[ix]+row[ix+1]+row[ix+n]-row[ix+n+1]==(2 if l==0 else 0)
    d = F(1)
    while d>R/8 or not first(C,h,L,d):
        d/=2
    for attempt in range(4):
        if time.monotonic()-start>255:
            return
        P = [a+d*b for a,b in zip(C[0],C[1])]
        charge = 2*n*n*cap*(d/R)**(J+1)/(1-d/R)
        certs = []
        worst = F(1)
        for l in range(2,J+1):
            P = [p+d**l*f for p,f in zip(P,C[l])]
            def room(cert):
                mass,point=cert
                return 1-mass-2*n*n*max(abs(p-v) for p,v in zip(P,point))
            best = max(map(room,certs),default=F(-1))
            if best<=charge:
                dst = np.array([float(p-F(int(q),2)) for p,q in zip(P,Q)])[keep]
                sol = linprog(np.ones(len(Z)),A_eq=X,b_eq=dst,bounds=(0,None),
                              method="highs-ds",options={"time_limit":16.,
                              "primal_feasibility_tolerance":1e-10,
                              "dual_feasibility_tolerance":1e-10})
                if not sol.success:
                    print("LP stop",n,l,sol.message,flush=True)
                    break
                ix=np.flatnonzero(sol.x)
                w=np.floor(H*np.maximum(sol.x[ix],0)).astype(np.int64)
                if int(w.sum())>2*H:
                    break
                zz=w@(2*Z[ix].astype(np.int64)-Q)
                cert=(F(int(w.sum()),H),
                      [F(int(q),2)+F(int(v),2*H) for q,v in zip(Q,zz)])
                certs.append(cert)
                best=room(cert)
                if best<=charge and sol.fun>1+1e-10:
                    D=np.zeros(n*n)
                    D[keep]=sol.eqlin.marginals
                    for den in (16,256,65536):
                        I=np.rint(D/abs(D).max()*den).astype(np.int64)
                        gamma=int((Z@I).max())
                        for z in (d,d/2,d/4):
                            val=sum(z**m*sum(int(i)*f for i,f in zip(I,row))
                                    for m,row in enumerate(C))
                            err=int(abs(I).sum())*cap*(z/R)**(J+1)/(1-z/R)
                            if val-err>gamma:
                                print("EXACT SEPARATOR","h",list(map(str,h)),"z",z,
                                      "gamma",gamma,"projected excess >=",val-err,
                                      "D",I.reshape(n,n).tolist(),flush=True)
                                raise SystemExit
            worst=min(worst,best)
            if best<=charge:
                break
        else:
            # At z/d=x, partial-sum controls have weights x^l(1-x),
            # except the last, with weight x^J, which absorbs the tail.
            print("EXACT JOINT-LIMIT LOCAL","h",list(map(str,h)),"0 <= (b/a)^2 <=",d,
                  "degree",J,"LPs",len(certs),"minimum reserve >=",math.floor(worst*2**48),
                  "/2^48; tail charge <=",math.ceil(charge*2**48),"/2^48",flush=True)
            return
        print("uncertified control",n,l,"d",d,flush=True)
        d/=2

for lists in [
    [[F(1,2),1,2],[F(2,3),F(4,3),F(5,2)]],
    [[F(1,3),F(1,2),1,2],[F(3,2),F(5,3),2,F(5,2)]],
    [[F(1,2),F(2,3),1,F(3,2),2]]]:
    if time.monotonic()-start>255:
        break
    geo=face(len(lists[0]))
    for rs in lists:
        run(list(map(F,rs)),geo)
```
