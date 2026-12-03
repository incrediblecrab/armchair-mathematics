```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
from itertools import combinations, product, islice
from math import comb, sqrt
from functools import lru_cache
from scipy.optimize import linprog

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@lru_cache(None)
def K(n,a,k):
    return sum((-1)**i*C(a,i)*C(n-a,k-i) for i in range(k+1))

def run(n,d,pent=False):
    # y_o is the sum of B(S,T) over the whole symmetric ordered-pair orbit o.
    O=[(k,l,r) for l in range(d+1) for k in range(l+1) if (k+l)%2==0
       for r in range(max(0,k+l-n),k+1)]
    oi={o:i for i,o in enumerate(O)}
    p=len(O)
    mult=np.array([C(n,k)*C(k,r)*C(n-k,l-r)*(1+(k!=l)) for k,l,r in O])
    obj=np.array([int(k==l==1) for k,l,r in O])
    # Each harmonic block comes from up-lifts of prod_j (1_{a_j}-1_{b_j}).
    blocks=[]
    for j in range(min(n//2,d)+1):
        for par in (0,1):
            lev=[k for k in range(j,min(n-j,d)+1) if k%2==par]
            if not lev: continue
            A=np.zeros((len(lev),len(lev),p))
            for a,k in enumerate(lev):
                for b,l in enumerate(lev):
                    for h in range(j+1):
                        for c in range(min(k-j,l-j)+1):
                            v=(-1)**h*C(j,h)*C(k-j,c)*C(n-k-j,l-j-c)
                            if not v: continue
                            z=oi[min(k,l),max(k,l),j-h+c]
                            A[a,b,z]+=v*C(n,k)*C(n,l)/(2**j*C(n-2*j,l-j)*mult[z])
            assert np.allclose(A,A.transpose(1,0,2))
            blocks.append(A)
    pairs=[]
    tab=np.full((n+1,n+1,n+1),-1,dtype=int)
    for a in range(n+1):
        for b in range(a+1):
            for t in range(max(0,a+b-n),b+1):
                tab[a,b,t]=tab[b,a,t]=len(pairs)
                pairs.append((a,b,t))
    @lru_cache(None)
    def orient(a,b,t,k,l,r):
        # Sum over the cell counts of S; then choose T inside and outside S.
        s=0
        for u in range(min(t,k)+1):
            for v in range(min(a-t,k-u)+1):
                for w in range(min(b-t,k-u-v)+1):
                    z=k-u-v-w
                    m=C(t,u)*C(a-t,v)*C(b-t,w)*C(n-a-b+t,z)
                    s+=(-1)**(u+v)*m*K(k,u+w,r)*K(n-k,b-u-w,l-r)
        return s
    F=np.array([[(orient(a,b,t,k,l,r)+(orient(b,a,t,k,l,r) if k!=l else 0))/mult[i]
                 for i,(k,l,r) in enumerate(O)] for a,b,t in pairs])
    E=F[[tab[a,a,a] for a in range(n//2+1)]]
    rows=[]; rhs=[]
    def add(u,b):
        sc=max(np.max(np.abs(u)),abs(b),1e-18)
        rows.append(u/sc); rhs.append(b/sc)
    for A in blocks:
        for i in range(len(A)):
            add(-A[i,i],0)
            for j in range(i):
                for s in (-1,1):
                    add(-A[i,i]-A[j,j]+2*s*A[i,j],0)
    bounds=[(-m/sqrt(C(n,k)*C(n,l)),m/sqrt(C(n,k)*C(n,l))) for m,(k,l,r) in zip(mult,O)]
    # Triple configurations modulo permutation of coordinates and triangle vertices.
    bits=np.array(list(product(range(2),repeat=3)))
    feat=np.array([*bits.T,bits[:,0]*bits[:,1],bits[:,0]*bits[:,2],bits[:,1]*bits[:,2]])
    it=combinations(range(n+7),7)
    tri=set()
    while chunk:=list(islice(it,8000)):
        cuts=np.pad(np.array(chunk),((0,0),(1,1)),constant_values=0)
        cuts[:,0]=-1; cuts[:,-1]=n+7
        a,b,c,t,u,v=feat@(np.diff(cuts,axis=1)-1).T
        ix=np.sort(np.stack([tab[a,b,t],tab[a,c,u],tab[b,c,v]],axis=1),axis=1)
        tri.update(map(tuple,ix))
    cfg={3:np.array(sorted(tri))}
    def signs(m):
        return np.array([[s[i]*s[j] for i,j in combinations(range(m),2)]
                          for t in product((1,-1),repeat=m-1) for s in [(1,)+t]])
    if pent:
        N=2**n
        pt=np.array([[tab[x.bit_count(),y.bit_count(),(x&y).bit_count()] for x in range(N)] for y in range(N)])
        I=np.array(list(combinations(range(N),5)),dtype=np.int16)
        cfg[5]=np.stack([pt[I[:,i],I[:,j]] for i,j in combinations(range(5),2)],axis=1).astype(np.int16)
    for mode in ([0,3,5] if pent else [0,3]):
        for it in range(160):
            lp=linprog(-obj,A_ub=np.asarray(rows),b_ub=rhs,A_eq=E,b_eq=np.ones(len(E)),
                       bounds=bounds,method="highs",options={"primal_feasibility_tolerance":1e-9,
                       "dual_feasibility_tolerance":1e-9})
            if not lp.success:
                print(n,d,mode,lp.message,flush=True);return
            y=lp.x; h=F@y
            worst=0.; mine=0.
            for A in blocks:
                eig,U=np.linalg.eigh(A@y)
                mine=min(mine,eig[0])
                for q in U[:,eig<-1e-8].T:
                    add(-np.einsum("i,ijp,j->p",q,A,q),0)
            for m,I in cfg.items():
                if m>mode: continue
                sg=signs(m)
                for lo in range(0,len(I),16000):
                    J=I[lo:lo+16000]
                    val=h[J]@sg.T+(m-1)/2
                    worst=min(worst,val.min())
                    for j in range(len(sg)):
                        r=val[:,j].argmin()
                        if val[r,j]<-1e-8: add(-sg[j]@F[J[r]],(m-1)/2)
            if mine>=-1e-8 and worst>=-1e-8: break
        print("n,d,mode",n,d,mode,"max",round(-lp.fun,9),"ratio",round(-lp.fun/d,7),
              "iterations",it+1,"eig/cut violations",mine,worst,flush=True)
for n in (5,6,7,9,12,16):
    run(n,3,pent=(n==5))
```
