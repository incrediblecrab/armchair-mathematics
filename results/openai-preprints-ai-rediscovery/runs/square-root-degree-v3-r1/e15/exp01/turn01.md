```python
import numpy as np, math, itertools, time
from functools import lru_cache
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix
from scipy import __version__ as scipy_version
print("scipy",scipy_version,flush=True)

# Simultaneously permute m matched seed/unused pairs, leaving one bit z.
# The z slices have degree <= d and their difference has degree <= d-1.
def model(m,d):
    T=[(a,b,c) for c in range(m+1) for a in range(m+1-c) for b in range(m+1-c-a)]
    N=len(T); ix={t:i for i,t in enumerate(T)}
    def size(t):
        a,b,c=t
        return math.comb(m,c)*math.comb(m-c,a)*math.comb(m-c-a,b)
    # K[mask,point orbit] sums the Walsh character over that orbit.
    @lru_cache(None)
    def row(na,nb,nc,nd):
        if na+nb+nc+nd==0: return {(0,0,0):1}
        counts=[na,nb,nc,nd]
        j=next(j for j,v in enumerate(counts) if v)
        counts[j]-=1
        r={}
        for (a,b,c),v in row(*counts).items():
            for k,t in enumerate([(a,b,c),(a+1,b,c),(a,b+1,c),(a,b,c+1)]):
                r[t]=r.get(t,0)+(1 if (j&k).bit_count()%2==0 else -1)*v
        return r
    eq=[]
    for a,b,c in T:
        e=a+b+2*c
        if e<d: continue
        rr=row(m-a-b-c,a,b,c)
        v=np.array([rr.get(t,0) for t in T])
        if e>d: eq.append(np.r_[v,v])
        eq.append(np.r_[v,-v])
    W=np.array([size(t) for t in T])
    H=np.array([2*m-2*(a+b+2*c) for a,b,c in T])
    # Maximize E[f(H+z+1)]; the opposite branch is equivalent by -f(-x).
    gain=np.r_[W*(H+2),W*H]
    # y=(1+f)/2. Strict improvement over sqrt(d) is an integer threshold.
    mass=2**(2*m+1)
    threshold=(mass+math.isqrt(d*mass**2))//2+1
    seed=np.tile([int(2*(a+c)<m) for a,b,c in T],2)
    return T,np.array(eq,dtype=int),gain,threshold,seed,mass

for m,d in [(7,7),(8,9),(10,11)]:
    T,A,g,t,y0,mass=model(m,d)
    assert np.all(A@y0==0) and sum(g)==mass
    L=linprog(-g,A_eq=csr_matrix(A),b_eq=np.zeros(len(A)),bounds=(0,1),method="highs")
    print("n,d",2*m+1,d,"rows,vars",A.shape,"seed",2*(g@y0)/mass-1,
          "LP",round(-2*L.fun/mass-1,8),"integer threshold",t,flush=True)
    if m==7:
        # Valid relaxation of the signed-product search: no limitations on the
        # multiplicities of degree-d pin products, but Boolean on every orbit.
        B=csr_matrix(np.vstack((A,g)))
        clock=time.monotonic()
        R=milp(-g,integrality=np.ones(len(g)),bounds=Bounds(0,1),
            constraints=LinearConstraint(B,np.r_[np.zeros(len(A)),t],
                                           np.r_[np.zeros(len(A)),np.inf]),
            options={"time_limit":12,"mip_rel_gap":0})
        print("MILP status",R.message,"seconds",round(time.monotonic()-clock,2),flush=True)
        if R.x is not None:
            y=np.rint(R.x).astype(int)
            print("candidate",g@y,"verified",bool(np.all(A@y==0) and g@y>=t),
                  "bits",hex(sum(int(v)<<i for i,v in enumerate(y))),flush=True)
```
