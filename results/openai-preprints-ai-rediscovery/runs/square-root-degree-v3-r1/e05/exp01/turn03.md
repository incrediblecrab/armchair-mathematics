```python
from math import comb, prod
from itertools import product
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix
def ch(n,k): return comb(n,k) if 0<=k<=n else 0
def K(n,j,k):
    return sum((-1)**s*ch(j,s)*ch(n-j,k-s) for s in range(k+1))
def run(ns,neg,types,secs):
    Q=list(product(*(range(n+1) for n in ns)))
    S=[s for s in Q if sum(s) in (1,3,5)]
    # For q of weight <=7 use an integer negative count; oddness handles complements.
    V=[q for q in Q if sum(q)<=7 and (sum(q)<7 or q<=tuple(n-i for n,i in zip(ns,q)))]
    m,h=len(S),len(V)
    dim=2*m+h
    A=[];low=[];high=[]
    def add(a,l,u):
        A.append(a+[0]*(dim-len(a))); low.append(l); high.append(u)
    def fixed(a,t): add(a,t,t)
    for k,Y in [(1,36),(3,-80),(5,60)]:
        fixed([int(sum(s)==k) for s in S],Y)
    for i,(n,t) in enumerate(zip(ns,neg)):
        fixed([s[i] for s in S],16*t*n)
        if types:
            for k,v in zip([1,3],types[i]):
                fixed([s[i]*int(sum(s)==k) for s in S],n*v)
    def size(q):return prod(ch(n,a) for n,a in zip(ns,q))
    for j,q in enumerate(V):
        a=[prod(K(n,b,c) for n,b,c in zip(ns,s,q)) for s in S]+[0]*h
        a[m+j]=32
        fixed(a,16*size(q))
    for j,s in enumerate(S):
        # z is a lower bound for the norm of the coefficients in this orbit
        for k in range(-5,8):
            a=[0]*dim;a[j]=2*k+1;a[m+h+j]=-1
            add(a,-np.inf,k*(k+1)*size(s))
    A=csr_matrix(A)
    lb=np.r_[[-5*size(s) for s in S],np.zeros(h+m)]
    ub=np.r_[[7*size(s) for s in S],[size(q) for q in V],[256]*m]
    obj=np.r_[np.zeros(m+h),np.ones(m)]
    print("groups",ns,"orbits",m,h,flush=True)
    for integ in [np.zeros(dim),np.r_[np.ones(m+h),np.zeros(m)]]:
        res=milp(obj,integrality=integ,bounds=Bounds(lb,ub),
                 constraints=LinearConstraint(A,low,high),
                 options={'time_limit':secs,'mip_rel_gap':0})
        print("status",res.status,"minimum energy",res.fun,
              "dual bound",res.get('mip_dual_bound'),flush=True)
        if res.fun is not None and res.fun>256.00001 and res.status==0:break
        if res.status==2:break
run([8,6],[0,1],None,45)
run([8,6],[0,1],[(0,0),(0,0)] if False else None,1) if False else None
# The four reported types allow us to split out either exceptional coordinate or both.
run([7,1,6],[0,0,1],[(2,-16),(4,-24),(3,-104/6)],40)
run([8,5,1],[0,1,1],[(18/8,-136/8),(3,-18),(3,-14)],40)
run([7,1,5,1],[0,0,1,1],[(2,-16),(4,-24),(3,-18),(3,-14)],100)
```
