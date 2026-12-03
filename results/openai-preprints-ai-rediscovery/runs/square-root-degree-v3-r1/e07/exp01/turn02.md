```python
# Full permutation-invariant cubic Gram relaxation (not just one lift).
# Separate PSD eigenvectors, all triangle cuts, and all signed pentagons.
import os
for k in ["OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"]:
    os.environ[k]="1"
import numpy as np
from itertools import combinations, product, islice
from scipy.optimize import linprog
from threadpoolctl import threadpool_limits
threadpool_limits(1)

def run(n, pent):
    N=1<<n
    S=[s for s in range(N) if s.bit_count()<=3]
    D=len(S)
    def orbit(s,t):
        i,j=sorted((s.bit_count(),t.bit_count()))
        return (i,j,(s&t).bit_count())
    orb=sorted({orbit(s,t) for s in S for t in S if (s.bit_count()+t.bit_count())%2==0})
    O=len(orb)
    om={v:i for i,v in enumerate(orb)}
    idx=np.array([[om.get(orbit(s,t),O) for t in S] for s in S])
    def collect(mat):
        return np.bincount(idx.ravel(),weights=mat.ravel(),minlength=O+1)[:O]
    W=np.array([[(-1)**((x&s).bit_count()) for s in S] for x in range(N)])
    # H-orbit features.
    reps={}
    tab=np.empty((N,N),dtype=int)
    for x in range(N):
        for y in range(x+1):
            o=orbit(x,y)
            if o not in reps: reps[o]=(len(reps),x,y)
            tab[x,y]=tab[y,x]=reps[o][0]
    F=np.array([collect(np.outer(W[x],W[y])) for _,x,y in reps.values()])
    Aeq=F[np.unique(np.diag(tab))]
    objective=collect(np.outer([s.bit_count()==1 for s in S],[s.bit_count()==1 for s in S]))
    ub=[]; rhs=[]
    def add(a,b):
        norm=max(1,np.linalg.norm(a))
        ub.append(a/norm); rhs.append(b/norm)
    for i in range(D):
        e=np.zeros(D); e[i]=1; add(-collect(np.outer(e,e)),0)
    # Store only Gram-orbit indices for unsigned pairs in each point set.
    def configs(m):
        pr=list(combinations(range(m),2))
        A=np.array(list(combinations(range(N),m)),dtype=np.int16)
        ix=np.stack([tab[A[:,i],A[:,j]] for i,j in pr],axis=1).astype(np.int16)
        signs=np.array([[v[i]*v[j] for i,j in pr] for z in product([1,-1],repeat=m-1)
                        for v in [(1,)+z]],dtype=np.int16)
        return ix,signs
    allcfg={}
    for mode in ([0,3,5] if pent else [0,3]):
        if mode: allcfg[mode]=configs(mode)
        for it in range(250):
            lp=linprog(-objective,A_ub=np.asarray(ub),b_ub=rhs,A_eq=Aeq,
                       b_eq=np.ones(len(Aeq)),bounds=(-1,1),method='highs',
                       options={'primal_feasibility_tolerance':1e-9,
                                'dual_feasibility_tolerance':1e-9})
            if not lp.success:
                print(lp.message); break
            v=lp.x
            B=np.r_[v,0][idx]
            eig,Q=np.linalg.eigh(B)
            if eig[0]<-1e-8:
                for q in Q[:,eig<-1e-8].T:
                    add(-collect(np.outer(q,q)),0)
            h=F@v
            worst=0.
            for m,(ix,signs) in allcfg.items():
                # m+2*sum(sign_i sign_j H_ij) >= 1.
                for lo in range(0,len(ix),6000):
                    I=ix[lo:lo+6000]
                    vals=h[I]@signs.T+(m-1)/2
                    p,j=np.unravel_index(vals.argmin(),vals.shape)
                    worst=min(worst,vals[p,j])
                    if vals[p,j]<-1e-7:
                        add(-signs[j]@F[I[p]],(m-1)/2)
            if eig[0]>=-1e-8 and worst>=-1e-7: break
        print("n",n,"degree 3","cuts up to",mode,"objective",round(-lp.fun,9),
              "iterations",it+1,"min eig",round(eig[0],10),"min cut slack",round(worst,9),flush=True)
run(5,True)
run(6,False)
run(7,False)
```
