```python
import numpy as np
from itertools import product
from math import comb
from scipy.optimize import linprog
from threadpoolctl import threadpool_limits

def comps(k,m):
    if m==1:
        yield (k,)
    else:
        for i in range(k+1):
            for r in comps(k-i,m-1):
                yield (i,)+r

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def flag_sdp(n,m=53):
    # Rows: statuses of the first pattern; columns: statuses of the second.
    # P,N,* have sizes 2,5,n-7. The test flag is an arbitrary (2,5)-pattern,
    # not necessarily a member. Its orbit relative to each member is a feature.
    S=(2,5,n-7)
    tabs=[]
    for p in comps(2,3):
        for q in comps(5,3):
            r=tuple(a-b-c for a,b,c in zip(S,p,q))
            if min(r)>=0:
                tabs.append(p+q+r)
    idx={a:i for i,a in enumerate(tabs)}
    good=[i for i,t in enumerate(tabs) if t[1]+t[3] or t==(2,0,0,0,5,0,0,0,n-7)]
    selfidx=idx[(2,0,0,0,5,0,0,0,n-7)]
    N=len(good); L=len(tabs)
    ids=np.full((3,3,6,6),-1)
    for i,t in enumerate(tabs):
        ids[t[0],t[1],t[3],t[4]]=i
    # Allocate the free test flag's two positive and five negative positions
    # to the nine intersection cells of the pair.
    P=np.repeat(np.array(list(comps(2,9)),dtype=np.int16),C(13,8),axis=0)
    Q=np.tile(np.array(list(comps(5,9)),dtype=np.int16),(C(10,8),1))
    def tid(P,Q,transpose):
        a=P.reshape(-1,3,3).sum(1 if transpose else 2)
        b=Q.reshape(-1,3,3).sum(1 if transpose else 2)
        return ids[a[:,0],a[:,1],b[:,0],b[:,1]]
    fi=tid(P,Q,False); fj=tid(P,Q,True)
    mult=np.zeros((n+1,3,6))
    for a,p,q in product(range(n+1),range(3),range(6)):
        mult[a,p,q]=C(a,p)*C(a-p,q)
    total=C(n,2)*C(n-2,5)
    K=[]
    for i in good:
        w=np.ones(len(P))
        for j,s in enumerate(tabs[i]):
            w*=mult[s,P[:,j],Q[:,j]]
        nz=w>0
        assert np.all(fi[nz]>=0) and np.all(fj[nz]>=0) and w.sum()==total
        a=np.bincount(fi[nz]*L+fj[nz],weights=w[nz],minlength=L*L).reshape(L,L)
        K.append((a+a.T)/(2*total))
    mu=np.diag(K[good.index(selfidx)]).copy()
    K=np.array(K)
    assert np.min(mu)>0
    K=K/np.sqrt(mu[None,:,None]*mu[None,None,:])-np.sqrt(mu[:,None]*mu[None,:])
    # s_i = average number of members of type i seen from a member.
    eq=[np.ones(N),np.eye(N)[good.index(selfidx)]]
    vals=[m,1]
    for j,i in enumerate(good):
        rev=good.index(idx[tuple(np.array(tabs[i]).reshape(3,3).T.ravel())])
        if j<rev:
            eq.append(np.eye(N)[j]-np.eye(N)[rev]); vals.append(0)
    ub=[]; rhs=[]
    for k in product(*(range(s+1) for s in S)):
        row=[]
        for i in good:
            t=tabs[i]
            row.append(np.prod([C(t[3*j+2],k[j]-t[3*j])/C(S[j],k[j]) for j in range(3)]))
        if max(row)>0:
            ub.append(row);rhs.append(1)
    for it in range(150):
        lp=linprog(np.zeros(N),A_eq=eq,b_eq=vals,A_ub=ub,b_ub=rhs,bounds=(0,None),method="highs")
        if not lp.success:
            print(n,it,lp.message,flush=True)
            return
        M=np.einsum("i,ijk->jk",lp.x,K)
        ev,V=np.linalg.eigh(M)
        if ev[0]>=-1e-7:
            print(n,it,"passes two-pattern SDP",ev[0],flush=True)
            return
        for v in V[:,ev < -1e-7].T:
            row=-np.einsum("j,ijk,k->i",v,K,v)
            scale=np.max(np.abs(row))
            ub.append(row/scale);rhs.append(0)
    print(n,"iteration cap",ev[0],flush=True)

with threadpool_limits(limits=1):
    for n in (34,24,28,20):
        flag_sdp(n)
```
