```python
import os
for v in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[v]="1"
import numpy as np
from itertools import product
from math import comb
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,coo_matrix,vstack,block_diag
from functools import lru_cache

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

@lru_cache(None)
def prob(n,j,p,q):
    return C(n-p-q,j-p)/C(n,j)

# Keep the singleton-positive indicator as a root type. Count conflicts for
# each pair of widths separately, subtracting excess adjacent-edge hits.
def check(n,M):
    Z,V,E=M
    g=3*Z+2*V+E-52
    blocks=[]; glob=[]; eqs=[]
    for d,h in product(range(min(11,n-1)+1),range(min(1,V)+1)):
        l=n-1-d
        if h and d>6:continue
        T=[(b,r,p,q) for b in range(3) if M[b] for r in (-1,0,1)
           if b>=int(r==1) and not(b==1 and r==1 and not h)
           and not(b==2 and r==1 and not d)
           for p in range(b-int(r==1)+1) for q in range(8-b-int(r==-1))
           if (r!=1 or b!=2 or p==1) and (b!=1 or r!=1 or q==d)
           and p+q<=d and 7-int(r!=0)-p-q<=l]
        if not T:continue
        T=np.array(T)
        b,r,p,q=T.T
        ps=(r==1).astype(int);ng=(r==-1).astype(int)
        P=b-ps-p; Q=7-b-ng-q
        S=3-b
        U=[];R=[];F=[];A=[]
        def le(row,rhs):U.append(row);R.append(rhs)
        def eq(row,rhs):F.append(row);A.append(rhs)
        for i in range(3):
            if M[i]:eq(b==i,M[i])
        eq((b==1)*ps,h);eq((b==2)*ps,d)
        star=(b==2)*ps*q
        le(-star,-C(d,2))
        for a in (-1,1):
            le(np.where(r==0,0,np.where(r!=a,-S,np.where(ps,S+1,S-1))),-g)
        for near,num in ((True,d),(False,l)):
            x,y=(p,q) if near else (P,Q)
            # Equal-sign pair fold and both orientations of opposite-sign fold.
            le(ps*((S+1)*x-S*y)+ng*((S-1)*y-S*x),-num*g)
            le((r==0)*(x-y)+ps*(-S*x+(S-1)*y)+ng*((S+1)*x-S*y),-num*g)
            le((num-x-y)*(ps-ng)+ps*(-S*x+(S+1)*y)+ng*((S-1)*x-S*y),-num*g)
        # Each non-star edge avoiding the root's negative literal must
        # conflict with all d star edges; similarly for singleton patterns.
        # Tighter cut localized to edges wholly in N(v): an outside negative
        # on a star cannot hit such an edge. Inside, it hits at most d-1.
        inside=(b==2)*(r==0)*(p==2)
        le(inside*(d-q)-(d-1)*star,0)
        outside=(b==2)*(r==0)*(p==0)
        le(outside*(d-q)-min(11,l-1)*(b==2)*ps*(5-q),0)
        for a in (-1,1):
            for j in range(d+1):
                left=(r!=-a)*np.array([prob(d,j,int(x),int(y)) for x,y in zip(p,q)])
                if not left.any():continue
                for k in range(l+1):
                    le(left*np.array([prob(l,k,int(x),int(y)) for x,y in zip(P,Q)]),1)
        # Discard impossible root types before global glue, with integer
        # rounding on the total number of negative inclusions at this root.
        F=np.array(F,dtype=float); A=np.array(A)
        U=np.array(U,dtype=float);R=np.array(R)
        def opt(c):
            return linprog(c,A_eq=F,b_eq=A,A_ub=U,b_ub=R,bounds=(0,None),method="highs")
        lo=opt(ng)
        if not lo.success:continue
        hi=opt(-ng)
        assert hi.success
        lb=int(np.ceil(lo.fun-1e-7));ub=int(np.floor(-hi.fun+1e-7))
        if lb>ub:continue
        U=np.vstack((U,ng,-ng));R=np.r_[R,ub,-lb]
        blocks.append(csr_matrix(np.column_stack((U,-R))))
        eqs.append(csr_matrix(np.column_stack((F,-A))))
        def row(x,c=0):return np.r_[x,c]
        nil=np.zeros(len(T))
        G=[row(nil,1)]
        for i,m in enumerate(M):
            if m:
                for s in (-1,1):G.append(row((b==i)*(r==s)))
        # Number of witness literals covering ordered pattern pairs
        # (positive of type i, negative of type j).
        for i,j in [(0,1),(0,2),(1,1),(1,2),(2,2)]:
            if not (M[i] and M[j]):continue
            deg=[0,h,d]
            cap=deg[i]*(b==j)*ng
            if i!=j:cap+=deg[j]*(b==i)*ng
            if i==j==2:G.append(row(cap-star,C(d,2)))
            else:G.append(row(cap))
        glob.append(G)
    if not blocks:return 2
    U=block_diag(blocks,format="csr");F=block_diag(eqs,format="csr")
    G=np.hstack(glob)
    rhs=[n]
    for i,m in enumerate(M):
        if m:rhs.extend([m*(7-i),m*i])
    k=len(rhs);bounds=[]
    for i,j in [(0,1),(0,2),(1,1),(1,2),(2,2)]:
        if M[i] and M[j]:bounds.append(C(M[i],2) if i==j else M[i]*M[j])
    res=linprog(np.zeros(F.shape[1]),A_eq=vstack((F,csr_matrix(G[:k]))),
                b_eq=np.r_[np.zeros(F.shape[0]),rhs],
                A_ub=vstack((U,csr_matrix(-G[k:]))),
                b_ub=np.r_[np.zeros(U.shape[0]),-np.array(bounds)],
                bounds=(0,None),method="highs")
    return res.status

for z,v,e,ns in [(0,0,53,[23,24]),(0,1,51,range(21,27)),(0,2,49,range(21,27)),
                  (0,3,47,range(22,27)),(0,4,45,range(23,26)),(1,0,50,[22,23])]:
    for n in ns:print((n,z,v,e),check(n,(z,v,e)),flush=True)
```
