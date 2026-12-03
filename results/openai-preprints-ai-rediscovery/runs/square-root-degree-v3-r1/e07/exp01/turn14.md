```python
# Use unrestricted odd cuts to test many integer linear combinations of
# whole Hamming layers at once. All resulting LP rows are independent of n.
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
from scipy.optimize import linprog
from itertools import product, combinations
from math import comb

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def experiment(d):
    O=[(k,l,r) for l in range(d+1) for k in range(l+1) if (k+l)%2==0
       for r in range(k+1)]
    P=len(O)
    E=np.array([[int(k+l-2*r==2*j) for k,l,r in O] for j in range(d+1)])
    e=[1]+[0]*d
    obj=np.array([int(k==l==1) for k,l,r in O])
    laws=set()
    for M in (1,2,3,4,6,8,24):
        for i in range(M+1):
            for j in range(M-i+1):
                for h in range(M-i-j+1):
                    v=M-i-j-h
                    if M==24 and sum(s!=0 for s in (i,j,h,v))>2:continue
                    a=(i+j-h-v)/M; b=(i+h-j-v)/M; t=(i+v-j-h)/M
                    if a>=0:laws.add((a,b,t))
    a,b,t=np.array(sorted(laws)).T
    # y_o is the sum over ordered Fourier pairs in the orbit, both orientations.
    # H(x,x)=1 averaged at arbitrary iid bias gives E y=e. Pair evaluations
    # below are all actual expectations of signs, hence in [-1,1].
    rng=np.random.default_rng(1285)
    M=rng.dirichlet(np.ones(4)*0.45,size=500)
    aa,bb,tt=M@np.array([1,1,-1,-1]),M@np.array([1,-1,1,-1]),M@np.array([1,-1,-1,1])
    F=np.array([(aa**(k-r)*bb**(l-r)+aa**(l-r)*bb**(k-r))*tt**r/2
                for k,l,r in O]).T
    rows=list(F)+list(-F); rhs=[1.]*(2*len(F))
    # PSD of the incidence-summed Gram matrices.
    blocks=[]
    for j in range(d+1):
        for par in range(2):
            lv=list(range(j+((j-par)%2),d+1,2))
            if not lv:continue
            A=np.zeros((len(lv),len(lv),P))
            for z,(k,l,r) in enumerate(O):
                if k not in lv or l not in lv:continue
                h,u=lv.index(k),lv.index(l)
                A[h,u,z]=A[u,h,z]=C(r,j)/(1+(h!=u))
            blocks.append(A)
            for i in range(len(lv)):
                rows.append(-A[i,i]);rhs.append(0.)
    # For q marked coordinates take an alternating q-face times a symmetric
    # signed bulk measure. Its bulk Walsh moment on h coordinates is lambda_h.
    # Each indicator of layer j in m=d-q coordinates has an integer extension
    # to every larger dimension with the same <=m marginals (upper Mobius).
    pool=[[],[]]
    for q in range(d+1):
        m=d-q
        K=np.array([[sum((-1)**i*C(h,i)*C(m-h,j-i) for i in range(h+1))
                     for h in range(m+1)] for j in range(m+1)])
        zs=set()
        for u in range(m+1):
            for v in range(u,m+1):
                for s in (-1,1):
                    zz=np.zeros(m+1,int);zz[u]+=1;zz[v]+=s
                    if np.any(zz):zs.add(tuple(zz))
            zz=np.zeros(m+1,int);zz[u]=1;zs.add(tuple(zz))
        for z in product((-1,1),repeat=m+1):
            if z[0]==1:zs.add(z)
        Z=np.array(sorted(zs)); vals=Z@K
        def store(mode,R,B):
            R=np.asarray(R,dtype=float).reshape(-1,P)
            B=np.full(len(R),B,dtype=float)
            sc=np.maximum(1,np.maximum(np.abs(R).max(axis=1),abs(B)))
            pool[mode].append((R/sc[:,None],B/sc))
        for mode in (0,1):
            if mode==0:
                if q==0:continue
                U=np.ones((1,m+1),int)
            else:
                U=vals
            # Odd bulk mass gives ||D||² >= 1 directly for q=0.
            if q==0:
                V=U[U[:,0]%2==1]
                ax=np.unique(a)
                if len(V):
                    N=np.stack([V[:,k,None]*V[:,l,None]*ax**(k+l-2*r)
                                for k,l,r in O],axis=-1)
                    store(mode,-N,-1)
                U=U[U[:,0]%2==0]
            if not len(U):continue
            for root in ((1,-1) if q else (1,)):
                # root is the anchor's sign on all marked positions. Since D
                # has even mass, ||D||² >= 2 |<D,f(anchor)>| is an odd cut.
                def cross(k,l,r):
                    v=0*a
                    if k>=q:
                        for h in range(q+1):
                            v0=C(r,h)*C(k-r,q-h)
                            if v0:
                                v=v+v0*root**h*a**(k-r-q+h)*b**(l-r)*t**(r-h)
                        return U[:,k-q,None]*v
                    return np.zeros((len(U),len(a)))
                R=np.stack([cross(k,l,r)+cross(l,k,r) for k,l,r in O],axis=-1)
                H=np.stack([2**q*C(r,q)*U[:,max(0,k-q),None]*U[:,max(0,l-q),None]*
                            a**(k+l-2*r) for k,l,r in O],axis=-1)
                store(mode,R-H,0);store(mode,-R-H,0)
    active=[]
    for mode in (0,1):
        active+=pool[mode]
        for it in range(150):
            lp=linprog(-obj,A_ub=np.asarray(rows),b_ub=rhs,A_eq=E,b_eq=e,
                       bounds=(None,None),method="highs",
                       options={"dual_feasibility_tolerance":1e-9,
                                "primal_feasibility_tolerance":1e-9})
            if not lp.success:
                print("LP stopped",d,mode,it,lp.message,flush=True);return
            worst=0.
            for R,B in active:
                v=R@lp.x-B
                # Take a few independent violations across each pool.
                ix=np.argpartition(v,-min(4,len(v)))[-4:]
                for i in ix:
                    if v[i]>2e-8:
                        rows.append(R[i]);rhs.append(B[i]);worst=max(worst,v[i])
            for A in blocks:
                ev,V=np.linalg.eigh(A@lp.x)
                for i in np.flatnonzero(ev < -2e-8):
                    rows.append(-np.einsum("i,ijp,j->p",V[:,i],A,V[:,i]))
                    rhs.append(0.);worst=max(worst,-ev[i])
            if not worst:break
        print("degree",d,"ordinary faces" if mode==0 else "integer projected layers",
              "LP upper",round(-lp.fun,9),"upper/d",round(-lp.fun/d,7),
              "iterations",it+1,"remaining violation",worst,flush=True)

for d in (3,4,5,6):
    experiment(d)
```
