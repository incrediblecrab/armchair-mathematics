```python
import itertools as it
from collections import Counter
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# Inverse Fourier sieve for all fourteen singletons at once. Center U at
# its mean; total(W)=total(U) before centering, and both are zero after.
V=(np.arange(2187)[:,None]//(3**np.arange(7))%3).astype(np.int16)
pw=3**np.arange(7)
neg=((-V)%3)@pw
lines=np.flatnonzero(np.arange(2187)<neg)
dot=(V[lines]@V.T)%3
occ=np.array(list(it.product(range(3),repeat=8)),dtype=np.int16)
sz=occ.sum(1)
weights=2**(occ==1).sum(1)
# A projective character sees populations a,b,c; its values on W sum
# to zero, so b=c mod 3. E[j,r] counts indexed j-subsets in residue r.
profiles=[(14-b-c,b,c) for b in range(15) for c in range(15-b) if (b-c)%3==0]
E=np.zeros((8,3,len(profiles)),dtype=np.int64)
for h,(a,b,c) in enumerate(profiles):
    for i,j,k in it.product(range(a+1),range(b+1),range(c+1)):
        if i+j+k<=7:
            E[i+j+k,(j+2*k)%3,h]+=comb(a,i)*comb(b,j)*comb(c,k)
assert all(np.all(E[j].sum(0)==comb(14,j)) for j in range(8))

for d,extra in [(6,(x,)) for x in (0,4,13,41,80,121,368)]+[(7,())]:
    U0=V[list(tuple(pw[:d])+(0,)+extra)]
    U=(U0-2*U0.sum(0))%3
    u=(U@pw).tolist()
    assert not np.any(U.sum(0)%3)
    s=((occ@U)%3)@pw
    R=np.zeros((17,2187),dtype=np.int64)
    np.add.at(R,(sz,s),weights)
    # Partition targets by invariants; no transitivity assumption is
    # needed. Count, not just detect, the weights in each pair-core layer.
    banned=np.zeros(2187,dtype=int)
    for x,y in it.combinations(set(u),2):
        banned[int(((-V[x]-V[y])%3)@pw)]=1
    mult=np.bincount(u,minlength=2187)
    sig=np.column_stack((R[:,neg].T,banned,mult,mult[neg],np.arange(2187)==0))
    _,inv=np.unique(sig,axis=0,return_inverse=True)
    K=int(inv.max()+1)
    first=np.array([np.flatnonzero(inv==k)[0] for k in range(K)])
    nk=np.bincount(inv)
    # For each character and each target cell count residues 0,1,2.
    # Orient each line canonically, then collapse identical responses.
    v0=np.stack([np.bincount(row* K+inv,minlength=3*K).reshape(3,K).T
                 for row in dot])
    for h in range(len(v0)):
        b=tuple(v0[h,:,1]); c=tuple(v0[h,:,2])
        if b<c: v0[h]=v0[h][:,[0,2,1]]
    v,cap=np.unique(v0.reshape(len(lines),-1),axis=0,return_counts=True)
    v=v.reshape(-1,K,3)
    L=len(v); P=len(profiles)
    eq=[]; rhs=[]; ub=[]; bound=[]
    for h in range(L):
        row=np.zeros((L,P),dtype=int); row[h,:]=1
        eq.append(row.ravel()); rhs.append(int(cap[h]))
    def addrow(row,lb=None,hi=None):
        if lb is not None and hi==lb:
            eq.append(row.ravel()); rhs.append(lb)
        else:
            if lb is not None: ub.append(-row.ravel()); bound.append(-lb)
            if hi is not None: ub.append(row.ravel()); bound.append(hi)
    # 2187 times the cell count is nk*C plus the sum of these columns,
    # by 2 Re(omega^r)=3*[r=0]-1.
    for j in range(1,8):
        C=comb(14,j)
        coef=(3*(v@E[j])-nk[None,:,None]*C).transpose(1,0,2)
        for k,x in enumerate(first):
            forbidden=(R[15-j,neg[x]]>0 or
                       (j==1 and banned[x]) or
                       (j==2 and mult[neg[x]]>0) or (j==3 and x==0))
            if j==1 and max(mult)>1 and mult[x]==1:
                forbidden=True
            hi=0 if forbidden else (int(nk[k])*2187 if j==1 else None)
            off=int(nk[k])*C
            addrow(coef[k],-off,None if hi is None else hi-off)
        if j==1:
            kk=np.flatnonzero(mult[first]>0)
            off=int(nk[kk].sum())*C
            addrow(coef[kk].sum(0),hi=2187-off)
    A=csr_matrix(np.array(eq)); B=csr_matrix(np.array(ub))
    res=linprog(np.zeros(L*P),A_ub=B,b_ub=bound,A_eq=A,b_eq=rhs,
                bounds=(0,None),method="highs",options={"time_limit":45})
    print("core",d,extra,"target cells",K,"oriented character classes",L,
          "profile variables",L*P,"equalities",len(eq),"upper bounds",len(ub),
          "relaxation status",res.status,res.message,flush=True)
    if res.status==0:
        X=res.x.reshape(L,P)
        print("  fractional variables",int(np.sum(abs(X-X.round())>1e-6)),
              "distance to integrality",float(np.max(abs(X-X.round()))),flush=True)
```
