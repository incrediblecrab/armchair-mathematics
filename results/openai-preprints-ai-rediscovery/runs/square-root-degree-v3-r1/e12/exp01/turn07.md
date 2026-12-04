```python
from math import comb,isqrt,lcm
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Width seven, 53 rows all with five plus and two minus literals.
# Test each possible column (a,b) by a second, independent column-type
# LP in each of its two restrictions. Grandchildren use compressed layer
# capacities. No terminal-compression condition is imposed on the child.
@lru_cache(None)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def capacity(n,P,M,H):
    # H[i,j] is the multiplicity of row type (P[i],M[i]) in profile j.
    N=H.shape[1]
    if not N: return np.zeros(0,bool)
    width=np.max(np.where(H>0,(P+M)[:,None],0),axis=0)
    E=(P*M)@H
    h=np.minimum(n,np.maximum(width,np.array([cap[x] for x in E])))
    ok=width<=h
    for v in np.unique(h):
        j=np.flatnonzero((h==v)&ok)
        if not len(j): continue
        L=np.array([[C(v-int(p+m),k-int(m)) if v>=p+m else 0
                     for p,m in zip(P,M)] for k in range(v+1)])
        X=H[:,j]
        good=(L@X<=np.array([C(v,k) for k in range(v+1)])[:,None]).all(axis=0)
        for p,m in ((P,M),(M,P)):
            pure=X[m==0].sum(axis=0)
            good &= pure<=1
            single=X[m==1].sum(axis=0)
            good &= (2*p[m==1])@X[m==1]>=single*(single-1)
            for r in set(m)-{0}:
                nr=X[m==r].sum(axis=0)
                good &= nr<=C(v,int(r))
                for i in np.flatnonzero(m==0):
                    good &= (X[i]==0)|(nr<=C(v,int(r))-C(v-int(p[i]),int(r)))
        ok[j]=good
    return ok

cap=[(1+isqrt(1+8*e))//2 for e in range(1001)]

def exact_impossible(eq,rhs,lo,demand):
    # Farkas test. Correct rounding residuals using the column-count row.
    if not len(eq[0]): return True
    X=np.array(eq+lo).T; b=np.array(rhs+demand)
    res=linprog(np.zeros(len(b)),A_ub=np.vstack([-X,b]),
                b_ub=[0]*len(X)+[-1],bounds=[(None,None)]*len(eq)+
                [(None,0)]*len(lo),method="highs")
    if not res.success: return False
    y=np.rint(res.x*10**7).astype(np.int64)
    assert max(map(abs,y))<10**13
    y[len(eq):]=np.minimum(y[len(eq):],0)
    y[0]+=max(0,-int((X@y).min()))
    return bool(b@y<0)

@lru_cache(None)
def cols(q,p,m):
    return np.array([(a,b) for b in range(min(q,0 if m==0 else 1 if m==1 else 2*p+1)+1)
                     for a in range(min(q-b,0 if not p else q)+1)],dtype=int)

def packLP(n,P,M,Q,ts):
    k=len(Q)
    A=ts[:,:k].T; B=ts[:,k:].T
    eq=[np.ones(len(ts),int),*A,*B]
    rhs=[n,*(P*Q),*(M*Q)]
    lo=[]; demand=[]
    for i,j in combinations_with_replacement(range(k),2):
        lo.append(A[i]*B[j]+(A[j]*B[i] if i!=j else 0))
        demand.append(Q[i]*Q[j] if i!=j else C(int(Q[i]),2))
    for mask in range(1,1<<k):
        I=[i for i in range(k) if mask>>i&1]
        q=int(sum(Q[I])); ab=A[I].sum(axis=0)*B[I].sum(axis=0)
        for j in range(1,5):
            h=C(j+1,2)
            lo.append(ab+h*(ab>0))
            demand.append(C(q,2)+j*q-h)
    return exact_impossible(eq,rhs,lo,demand)

@lru_cache(None)
def child(n,p,m,q):
    # Types with zero count are harmless, avoided here for efficiency.
    keep=[i for i in range(len(q)) if q[i]]
    P=np.array([p[i] for i in keep],int); M=np.array([m[i] for i in keep],int)
    Q=np.array([q[i] for i in keep],int)
    if not len(Q): return False
    if not capacity(n,P,M,Q[:,None])[0]: return True
    k=len(Q)
    lists=[cols(int(c),int(a),int(b)) for c,a,b in zip(Q,P,M)]
    ix=np.indices(tuple(map(len,lists))).reshape(k,-1)
    ts=np.column_stack([lists[i][ix[i],j] for j in (0,1) for i in range(k)])
    for plus in (False,True):
        A,B=ts[:,:k].T,ts[:,k:].T
        F=Q[:,None]-A-B
        J=(P>0 if plus else M>0)
        pp=np.r_[P,P[J]-int(plus)]; mm=np.r_[M,M[J]-int(not plus)]
        H=np.vstack([F,(A if plus else B)[J]])
        ts=ts[capacity(n-1,pp,mm,H)]
        if not len(ts): return True
    return packLP(n,P,M,Q,ts)

for n in range(29,19,-1):
    root=[]
    for a,b in cols(53,5,2):
        if 2*a+5*b<n-1: continue
        F=53-int(a+b)
        if not capacity(n-1,np.array([5,4]),np.array([2,2]),np.array([[F],[a]]))[0]:
            continue
        if not capacity(n-1,np.array([5,5]),np.array([2,1]),np.array([[F],[b]]))[0]:
            continue
        root.append((int(a),int(b)))
    survive=[]; killed=Counter()
    for a,b in root:
        f=53-a-b
        if child(n-1,(5,5),(2,1),(f,b)):
            killed["minus"]+=1
        elif child(n-1,(5,4),(2,2),(f,a)):
            killed["plus"]+=1
        else: survive.append((a,b))
    ts=np.array(survive,int).reshape(-1,2)
    excluded=packLP(n,np.array([5]),np.array([2]),np.array([53]),ts)
    print("n",n,"one-column",len(root),"grandchild cuts",dict(killed),
          "remaining",len(survive),"exact exclusion",excluded,
          "surviving b ranges",[(b,min(v),max(v)) for b in range(12)
             if (v:=[a for a,t in survive if t==b])],flush=True)
```
