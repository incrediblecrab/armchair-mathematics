```python
import itertools, math, time
from functools import lru_cache
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix, vstack

def C(n,k):
    return math.comb(n,k) if 0 <= k <= n else 0

def dual(n,d):
    # Subtract a linear combination of all high Walsh levels from H+1.
    # This preserves the objective on every allowed correction polynomial.
    W=[C(n,k) for k in range(n+1)]
    H=[n+1-2*k for k in range(n+1)]
    K=[[sum((-1)**j*C(k,j)*C(n-k,h-j) for j in range(h+1))
        for k in range(n+1)] for h in range(d+1,n+1)]
    A=np.array(K,dtype=float)*W
    lp=linprog(-np.multiply(W,H),A_eq=A,b_eq=np.zeros(len(K)),bounds=(0,1))
    assert lp.success
    lam=[F(-float(q)).limit_denominator(10**7) for q in lp.eqlin.marginals]
    r=[F(H[k])-sum(t*row[k] for t,row in zip(lam,K)) for k in range(n+1)]
    upper=sum(w*max(F(0),v) for w,v in zip(W,r))
    return r,upper

# Orbit-lumped Boolean-lattice Möbius transform. A point has a first-only
# negative count a, second-only b and both-negative c. A submask of a double
# can keep either bit, both bits or neither. No Walsh floating-point data.
@lru_cache(None)
def pair(m):
    T=[(a,b,c) for c in range(m+1) for a in range(m-c+1) for b in range(m-c-a+1)]
    ix={t:i for i,t in enumerate(T)}
    k=np.array([a+b+2*c for a,b,c in T])
    w=np.array([C(m,a)*C(m-a,b)*C(m-a-b,c) for a,b,c in T])
    A=np.zeros((len(T),len(T)),dtype=np.int64)
    for h,(a,b,c) in enumerate(T):
        for i,j,z in itertools.product(range(a+1),range(b+1),range(c+1)):
            for u in range(c-z+1):
                for v in range(c-z-u+1):
                    l=ix[i+u,j+v,z]
                    A[h,l]+=(-1)**int(k[h]-k[l])*C(a,i)*C(b,j)*C(c,z)*C(c-z,u)*C(c-z-u,v)
    return k,w,A

def run(groups,d,secs):
    n=2*sum(groups)+1
    k,w,M=np.array([0,1]),np.array([1,1]),np.array([[1,0],[-1,1]])
    for m in groups:
        j,s,A=pair(m)
        k=(k[:,None]+j).ravel()
        w=np.kron(w,s)
        M=np.kron(M,A)
    A=csr_matrix(M[k>d]); del M
    g=w*(n+1-2*k)
    mass=1<<n
    t=(mass+math.isqrt(d*mass**2))//2+1
    # In fact 2^n E[y(H+1)] is a multiple of 2^(n-d+1) for odd d:
    # on a negative-bit monomial of size j its value is (1-j)2^(n-j).
    step=1<<(n-d+1)
    t=((t+step-1)//step)*step
    r,ub=dual(n,d)
    slack=ub-t
    lo=np.zeros(len(k)); hi=np.ones(len(k))
    for i,(j,s) in enumerate(zip(k,w)):
        if int(s)*abs(r[j])>slack:
            if r[j]>0: lo[i]=1
            if r[j]<0: hi[i]=0
    print("groups,d",groups,d,"variables",len(k),"exact gain upper",2*ub/mass-1,
          "rounded hit",F(2*t,mass)-1,"forced",int(sum(lo==hi)),flush=True)
    if slack<0: return
    mat=vstack([A,csr_matrix(g.reshape(1,-1))],format='csr')
    clock=time.monotonic()
    R=milp(np.zeros(len(k)),integrality=np.ones(len(k)),bounds=Bounds(lo,hi),
           constraints=LinearConstraint(mat,np.r_[np.zeros(A.shape[0]),t],
                                             np.r_[np.zeros(A.shape[0]),np.inf]),
           options={'time_limit':secs,'mip_rel_gap':0})
    print(R.message,round(time.monotonic()-clock,2),flush=True)
    if R.x is not None:
        y=np.rint(R.x).astype(np.int64)
        print("candidate",bool(np.all(A@y==0) and g@y>=t),
              "gain",F(2*int(g@y),mass)-1,
              "hex",hex(sum(int(v)<<i for i,v in enumerate(y))),flush=True)

for m,d in [(7,7),(8,9),(10,11)]:
    run((m,),d,15)
for m,d in [(7,7),(8,9),(10,11)]:
    run((m-1,1),d,30)
```
