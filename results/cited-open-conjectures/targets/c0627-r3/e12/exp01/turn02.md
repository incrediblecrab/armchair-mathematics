```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from itertools import permutations
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog

def fibres(n):
    return [(n-b-c,b,c) for b in range(n+1) for c in range(n-b+1)]

def cyclic(u):
    return min(u,u[1:]+u[:1],u[2:]+u[:2])

def neg(u):
    return (u[0],u[2],u[1])

def vol(u):
    return comb(sum(u),u[1])*comb(sum(u)-u[1],u[2])

# [x^i y^j] product_s (1+w^s x+w^(-s)y)^p_s in Z[w].
def table(cols,rows):
    n=sum(cols[0])
    out=np.empty((len(rows),len(cols),2),np.int64)
    for k,p in enumerate(cols):
        a=np.zeros((n+1,n+1),np.int64); b=np.zeros_like(a); a[0,0]=1
        for s in range(3):
            for _ in range(p[s]):
                ar=(a,-b,b-a); br=(b,a-b,-a)
                an=a.copy(); bn=b.copy()
                an[1:]+=ar[s][:-1]; bn[1:]+=br[s][:-1]
                an[:,1:]+=ar[-s][:,:-1]; bn[:,1:]+=br[-s][:,:-1]
                a,b=an,bn
        for j,(_,x,y) in enumerate(rows):
            out[j,k]=(a[x,y],b[x,y])
    return out

def experiment(r,seconds):
    start=monotonic()
    n=3+2*r; d=(3**r-1)//2
    P=sorted(u for u in fibres(9) if u[1]%3==u[2]%3)
    T=sorted(fibres(n))
    ix={u:i for i,u in enumerate(P)}; it={u:i for i,u in enumerate(T)}
    perms=list(permutations(range(3)))
    imgs={u:[tuple(u[i] for i in p) for p in perms] for u in P+T}
    profiles=[(ix[p],ix[q],it[t]) for i,p in enumerate(P) for q in P[i:] for t in T
              if not any((min(a,b),max(a,b),c)<(p,q,t)
                         for a,b,c in zip(imgs[p],imgs[q],imgs[t]))]
    A,B,C=np.array(profiles).T
    D=sorted({cyclic(u) for u in fibres(9)})
    def canon(p,q,t):
        p,q=sorted((cyclic(p),cyclic(q)))
        a,b=sorted((cyclic(neg(p)),cyclic(neg(q))))
        return min((p,q,t),(a,b,neg(t)))
    rows=sorted({canon(p,q,t) for i,p in enumerate(D) for q in D[i:] for t in T
                 if (p[1]-p[2]+q[1]-q[2]+t[1]-t[2])%3==0})
    zero={canon((9-i,i,0),(9-j,j,0),(n-h,h,0))
          for k in (3,21) for i in range(10) for j in range(10)
          for h in [k-i-j] if 0<=h<=n}
    di={u:i for i,u in enumerate(D)}
    E=table(P,D); F=table(T,T)
    def ascomplex(U,weights):
        return (U[:,:,0]+(-.5+np.sqrt(.75)*1j)*U[:,:,1])/np.array(weights)[:,None]
    e=ascomplex(E,list(map(vol,D))); f=ascomplex(F,list(map(vol,T)))
    def mul(x,y):
        a,b=x[...,0],x[...,1]; c,d=y[...,0],y[...,1]
        return np.stack((a*c-b*d,a*d+b*c-b*d),axis=-1)
    def exact_row(u):
        p,q,t=u; i,j,k=di[p],di[q],it[t]
        z=mul(mul(E[i,A],E[j,B])+mul(E[j,A],E[i,B]),F[k,C])
        return 2*z[:,0]-z[:,1]
    # Character inversion: the normalized count is proportional to
    # 1+Kx, x>=0. K includes both signs of each direction.
    K=np.empty((len(rows),len(profiles)),np.float64)
    for v,(p,q,t) in enumerate(rows):
        i,j,k=di[p],di[q],it[t]
        K[v]=((e[i,A]*e[j,B]+e[j,A]*e[i,B])*f[k,C]).real
    eq=[i for i,u in enumerate(rows) if u in zero]
    other=np.array([i for i,u in enumerate(rows) if u not in zero],dtype=int)
    print("rank",r,"columns",len(A),"full inequalities",len(other),
          "distinct forbidden rows",len(eq),flush=True)
    # Minimize the number of directions before imposing its rank upper
    # bound. Slacks guarantee that every intermediate LP is feasible.
    active=[]; used=set()
    for iteration in range(24):
        nr=len(eq); nu=len(active); m=nr+nu
        if seconds-(monotonic()-start)<5: break
        # Put all rows in >=1 form, doubling equalities with opposite sign
        # is unnecessary: use signed artificial variables for those rows.
        meq=np.column_stack((-K[eq],np.eye(nr),-np.eye(nr),np.zeros((nr,nu))))
        mub=(np.column_stack((-K[active],np.zeros((nu,2*nr)),-np.eye(nu)))
             if nu else None)
        lp=linprog(np.r_[np.ones(len(A)),np.full(2*nr+nu,20000.)],
                   A_eq=meq,b_eq=np.ones(nr),A_ub=mub,
                   b_ub=np.ones(nu) if nu else None,
                   bounds=(0,None),method="highs-ds",
                   options={"time_limit":min(42.,max(2.,seconds-(monotonic()-start)-2))})
        if not lp.success:
            print("LP stopped",lp.message,flush=True); break
        # Farkas pricing: forbidden rows have weight y of either sign,
        # ordinary rows have weight -u <= 0 in the 1+Kx convention.
        y=lp.eqlin.marginals
        u=-lp.ineqlin.marginals if nu else np.array([])
        obj=lp.fun
        x=lp.x[:len(A)]
        slack=1+K@x
        remaining=[v for v in other if v not in used and slack[v]<-1.e-7]
        print("iteration",iteration,"active",nu,"objective",round(obj,6),
              "artificial",round(sum(lp.x[len(A):]),8),"violated",len(remaining),
              "minimum",round(min(slack),6),flush=True)
        if obj>d+.01:
            # Multiply through by integer multinomials. Each exact row is
            # 2*vol(p)*vol(q)*vol(t) times the normalized row K.
            scale=10**22
            rhs=0; price=np.zeros(len(A),dtype=object); cert=[]
            for g,w in list(zip(eq,y))+list(zip(active,-u)):
                p,q,t=rows[g]; v=2*vol(p)*vol(q)*vol(t)
                z=round(float(w)*scale/v)
                if z:
                    cert.append((g,z)); rhs+=z*v
                    price-=z*exact_row(rows[g]).astype(object)
            cap=max(0,max(price)); gap=rhs-d*cap
            print("exact rhs",rhs,"max column",cap,"gap",gap,flush=True)
            if gap>0:
                print("certificate: indices in lexicographically sorted canonical rows",
                      cert,flush=True); break
        if not remaining:
            print("all split complete dual coefficients passed numerical separation",
                  "minimum mass",obj,flush=True); break
        remaining.sort(key=lambda i:slack[i])
        take=remaining[:18]
        active.extend(take); used.update(take)

for rank in (6,7):
    experiment(rank,137)
```
