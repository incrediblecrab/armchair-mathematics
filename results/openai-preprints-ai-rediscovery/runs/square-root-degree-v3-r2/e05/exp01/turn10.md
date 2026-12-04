```python
import os
for v in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[v]="1"
import numpy as np
from itertools import product,combinations
from math import comb
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,block_diag,vstack,hstack,diags

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def separate(A,b,mx):
    # All rows are integer, A x <= b, 0 <= x <= mx.
    # HiGHS merely suggests multipliers. Check the final contradiction over Z.
    A=A.tocsr().astype(np.int64)
    b=np.asarray(b,dtype=np.int64)
    s=np.maximum(1,np.maximum(abs(b),np.asarray(abs(A).max(axis=1).toarray()).ravel()))
    H=diags(1./s)@A
    lp=linprog(np.r_[np.zeros(A.shape[1]),1.],
               A_ub=hstack([H,csr_matrix(-np.ones((len(b),1)))]),b_ub=b/s,
               bounds=[(0,int(u)) for u in mx]+[(0,None)],method="highs")
    if not lp.success:return ("solver",lp.status)
    if lp.fun<1e-10:return ("passes",)
    for prec in (10**11,10**16,10**21):
        a=[0]*A.shape[1];rhs=0;num=0
        for i in np.flatnonzero(lp.ineqlin.marginals < 0):
            w=round(-float(lp.ineqlin.marginals[i])*prec/int(s[i]))
            if not w:continue
            num+=1;rhs+=w*int(b[i])
            lo,hi=A.indptr[i:i+2]
            for j,c in zip(A.indices[lo:hi],A.data[lo:hi]):
                a[j]+=w*int(c)
        if sum(min(0,v)*int(u) for v,u in zip(a,mx))>rhs:
            return ("EXACT",num)
    return ("uncertified",lp.fun)

def root_check(n,M):
    g=sum((3-i)*m for i,m in enumerate(M))-52
    blocks=[]; glob=[]; bounds=[]
    active=[b for b in range(3) if M[b]]
    for d,h in product(range(12),range(min(1,M[1])+1)):
        l=n-1-d
        if l<0 or (h and d>6):continue
        T=[(b,r,p,q) for b in active for r in (-1,0,1)
           if b>=int(r==1) and not(b==1 and r==1 and not h)
           and not(b==2 and r==1 and not d)
           for p in range(b-int(r==1)+1) for q in range(8-b-int(r==-1))
           if (r!=1 or b!=2 or p==1) and (b!=1 or r!=1 or q==d)
           and p+q<=d and 7-int(r!=0)-p-q<=l]
        if not T:continue
        b,r,p,q=np.array(T,dtype=np.int64).T
        ps=(r==1).astype(int);ng=(r==-1).astype(int)
        P=b-ps-p;Q=7-b-ng-q;S=3-b
        U=[]
        def le(row,rhs):
            U.append(np.r_[row,-rhs].astype(np.int64))
        def eq(row,rhs):
            row=np.asarray(row,dtype=np.int64)
            le(row,rhs);le(-row,-rhs)
        for i in active:eq(b==i,M[i])
        eq((b==1)*ps,h);eq((b==2)*ps,d)
        star=(b==2)*ps*q
        le(-star,-C(d,2))
        for a in (-1,1):
            le(np.where(r==0,0,np.where(r!=a,-S,np.where(ps,S+1,S-1))),-g)
        for x,y,num in ((p,q,d),(P,Q,l)):
            le(ps*((S+1)*x-S*y)+ng*((S-1)*y-S*x),-num*g)
            le((r==0)*(x-y)+ps*(-S*x+(S-1)*y)+ng*((S+1)*x-S*y),-num*g)
            le((num-x-y)*(ps-ng)+ps*(-S*x+(S+1)*y)+ng*((S-1)*x-S*y),-num*g)
        le((b==2)*(r==0)*(p==2)*(d-q)-(d-1)*star,0)
        le((b==2)*(r==0)*(p==0)*(d-q)-min(11,l-1)*(b==2)*ps*(5-q),0)
        # Disjointness on every conditional layer, without floating division.
        for j in range(d+1):
            u=np.array([C(d-i-k,j-i) for i,k in zip(p,q)],dtype=np.int64)
            if not u.any():continue
            for k in range(l+1):
                v=u*np.array([C(l-i-a,k-i) for i,a in zip(P,Q)],dtype=np.int64)
                for a in (-1,1):
                    w=v*(r!=-a)
                    if w.any():le(w,C(d,j)*C(l,k))
        blocks.append(csr_matrix(np.array(U)))
        bounds.extend([n*M[i] for i in b]+[n])
        G=[];gb=[]
        def gle(row,coef,rhs):
            G.append(np.r_[row,coef].astype(np.int64));gb.append(rhs)
        def geq(row,coef,rhs):
            row=np.asarray(row,dtype=np.int64)
            gle(row,coef,rhs);gle(-row,-coef,-rhs)
        geq(np.zeros(len(T)),1,n)
        for i in active:
            for a,s in ((1,i),(-1,7-i)):
                geq((b==i)*(r==a),0,M[i]*s)
            # Reverse the directed edge (root, neighbor), keeping the SAME
            # marked pattern. Count both orientations of every status pair.
            inN={1:p,-1:q,0:d-p-q}
            for a,c in combinations((-1,0,1),2):
                geq((b==i)*((r==a)*inN[c]-(r==c)*inN[a]),0,0)
        for i in active:
            for j in active:
                if i>j or (i==j==0):continue
                deg=(0,h,d)
                cap=deg[i]*(b==j)*ng
                if i!=j:cap+=deg[j]*(b==i)*ng
                if i==j==2:gle(-cap+star,-C(d,2),-C(M[i],2))
                else:gle(-cap,0,-(C(M[i],2) if i==j else M[i]*M[j]))
        glob.append(np.array(G))
    A=block_diag(blocks,format="csr")
    return separate(vstack((A,csr_matrix(np.hstack(glob)))),
                    [0]*A.shape[0]+gb,bounds)

R=[]
for z,v,e in product(range(2),range(14),range(66)):
    g=3*z+2*v+e-52
    if g<=0:continue
    for n in range(8,35):
        if C(n,2)*g>8*e-3*v-42*z:continue
        if all(z*C(n-7,j)+v*C(n-7,j-1)+e*C(n-7,j-2)<=C(n,j) for j in range(n+1)):
            R.append((n,z,v,e))
# The previous flag SDP excludes all n<=24 for v<=3,z=0 at score 53
# by padding; at score 54 discard one edge.
R=[t for t in R if not(t[0]<=24 and t[1]==0 and t[2]<=3)]
for n,z,v,e in sorted(R,reverse=True):
    print((n,z,v,e),root_check(n,(z,v,e)),flush=True)
```
