```python
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from time import monotonic
from collections import defaultdict
import numpy as np
from scipy.sparse import coo_matrix, hstack, csr_matrix
from scipy.optimize import linprog

# Necessary LP, not a row-symmetry assumption on the truth table.
# Randomly relabel equal-width rows and bits within rows. Keep the
# one-vertex marginals and both directed bichromatic-edge probabilities.
@lru_cache(None)
def facets(U,D,alpha,beta,m):
    def ok(a,b):
        x=alpha*a+beta*b
        return x*x < m
    border=[]
    for a in range(U+1):
        if not ok(a,0): break
        b=next(j for j in range(D,-1,-1) if ok(a,j))
        while len(border)>=2:
            x,y=border[-2]; z,w=border[-1]
            if (w-y)*(a-z) > (b-w)*(z-x): break
            border.pop()
        border.append((a,b))
    fs={(1,0,border[-1][0]),(0,1,border[0][1])}
    for (x,y),(z,w) in zip(border,border[1:]):
        i,j=y-w,z-x
        d=gcd(i,j); i//=d; j//=d
        fs.add((i,j,i*x+j*y))
    return fs

def lp(profile,m,l,H,R):
    # l <= r, H <= 1/r. A site may use only the integer hull of
    # a+l*b < sqrt(m) (false), H*a+b < sqrt(m) (true).
    n=sum(w*c for w,c in enumerate(profile,1))
    kinds=[]; L=0
    for w,c in enumerate(profile,1):
        if c:
            kinds.append((w,c,L)); L+=w
    start=(0,)*L
    xs=[start]; index={start:0}; depth=[0]; edges=[]
    for i,s in enumerate(xs):
        if depth[i]>R: break
        for w,c,k in kinds:
            for j in range(w):
                count=c-sum(s[k:k+w]) if j==0 else s[k+j-1]
                if count==0: continue
                t=list(s)
                if j: t[k+j-1]-=1
                t[k+j]+=1
                t=tuple(t)
                if t not in index:
                    index[t]=len(xs); xs.append(t); depth.append(depth[i]+1)
                edges.append((i,index[t],count*(w-j),t[k+j]*(j+1)))
    N=len(xs); V=N+2*len(edges)
    lo=np.zeros(V,dtype=np.int64); hi=np.ones(V,dtype=np.int64)
    hi[0]=0
    for i,s in enumerate(xs):
        if sum(s)==1:
            val=int(any(s[k+w-1] for w,c,k in kinds))
            lo[i]=hi[i]=val
    adj=[[] for _ in xs]
    er=[]; ec=[]; ev=[]
    for e,(i,j,up,dn) in enumerate(edges):
        u=N+2*e; v=u+1
        er.extend([e]*4); ec.extend([i,j,u,v]); ev.extend([1,-1,1,-1])
        adj[i].append((0,up,u,v)); adj[j].append((1,dn,v,u))
    E=coo_matrix((ev,(er,ec)),shape=(len(edges),V),dtype=np.int64).tocsr()
    ar=[]; ac=[]; av=[]; rhs=[]
    for x,ds in enumerate(adj):
        d=depth[x]
        if d>R: continue
        for out,(alpha,beta) in enumerate(((F(1),l),(H,F(1)))):
            for a,b,k in facets(n-d,d,alpha,beta,m):
                row=len(rhs)
                for down,count,u,v in ds:
                    coeff=(b if down else a)*count
                    if coeff:
                        ar.append(row); ac.append(v if out else u); av.append(coeff)
                if k:
                    ar.append(row); ac.append(x); av.append(-k if out else k)
                rhs.append(0 if out else k)
    A=coo_matrix((av,(ar,ac)),shape=(len(rhs),V),dtype=np.int64).tocsr()
    rhs=np.array(rhs,dtype=np.int64)
    res=linprog(np.r_[np.zeros(V),1],
        A_ub=hstack([A,-np.ones((len(rhs),1))],format='csr'),b_ub=rhs,
        A_eq=hstack([E,csr_matrix((E.shape[0],1))],format='csr'),b_eq=np.zeros(E.shape[0]),
        bounds=np.vstack([np.column_stack([lo,hi]),[0,np.inf]]),method='highs',
        options={'time_limit':12})
    if not res.success: return res.message
    if res.fun<1e-8: return 'LP feasible (not a table)'
    # Rigorous box-bounded Farkas test. Python integer arithmetic for
    # the final dot products; sparse int64 combinations checked in range.
    M=10**8
    mu=np.maximum(0,np.rint(-M*res.ineqlin.marginals)).astype(np.int64)
    nu=np.rint(-M*res.eqlin.marginals).astype(np.int64)
    assert (int(abs(A).sum())*int(mu.max())+int(abs(E).sum())*int(abs(nu).max()))<2**62
    z=A.T@mu+E.T@nu
    gap=sum(int(v)*int(a if v>=0 else b) for v,a,b in zip(z,lo,hi))-sum(
        int(v)*int(b) for v,b in zip(mu,rhs))
    return ('certified UNSAT',gap,M) if gap>0 else ('uncertified',res.fun)

for profile in [(0,10,0),(0,0,10),(0,5,5),(2,4,4),(3,7,0),(3,0,7)]:
    for l,H in [(F(1),F(1)),(F(3,2),F(2,3)),(F(2),F(1,2)),(F(3),F(1,3))]:
        t=monotonic()
        result=lp(profile,10,l,H,4)
        print(profile,'r=',l,result,'time',round(monotonic()-t,2),flush=True)
```
