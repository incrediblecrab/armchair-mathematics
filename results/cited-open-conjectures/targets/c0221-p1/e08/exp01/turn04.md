```python
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
import time
from itertools import permutations, product, combinations
from functools import lru_cache
import numpy as np
from scipy.sparse import coo_matrix

p=1009
@lru_cache(None)
def coord(n):
    W=[(a,b,c) for a,b in combinations(range(n),2) for c in (a,b)]
    W += [w for a,b,c in combinations(range(n),3) for w in ((a,b,c),(a,c,b))]
    I={w:i for i,w in enumerate(W)}
    T={}
    for a,b,c in product(range(n),repeat=3):
        i,j=sorted((a,b)); s=1 if a<b else -1
        T[a,b,c]=(() if a==b else ((I[c,j,i],s),(I[c,i,j],-s)) if c<i
                  else ((I[i,j,c],s),))
    return W,T

def rank(A):
    A=np.asarray(A,dtype=np.float64,order="C")%p
    nc=A.shape[1]; rk=0
    for l in range(0,nc,24):
        if not len(A): break
        t=min(24,nc-l); E=A[:,:t].astype(np.int32)
        used=np.zeros(len(A),bool); Y=[]; J=[]
        for h in range(t):
            nz=np.flatnonzero((~used)&(E[:,h]!=0))
            if not len(nz): continue
            y=int(nz[0]); used[y]=True; Y.append(y); J.append(h)
            if h+1<t:
                row=E[y,h+1:]*pow(int(E[y,h]),-1,p)%p
                E[:,h+1:]=(E[:,h+1:]-E[:,h,None]*row)%p
        if not J: A=A[:,t:]; continue
        C=A[Y].copy()
        for i,h in enumerate(J):
            v=(C[i]*pow(int(C[i,h]),-1,p))%p
            C=(C-C[:,h,None]*v)%p; C[i]=v
        R=A[~used]
        A=(R[:,t:]-R[:,J]@C[:,t:])%p
        rk+=len(J)
    return rk

@lru_cache(None)
def scalar(n,L):
    # Divided-power derivatives of Vandermonde indexed by Artin exponents.
    top=n*(n-1)//2
    pis=[(a,(-1)**sum(a[i]>a[j] for i,j in combinations(range(n),2)))
         for a in permutations(range(n))]
    return tuple(tuple((tuple(x-y for x,y in zip(a,g)),sg) for a,sg in pis
                       if all(x>=y for x,y in zip(a,g)))
                 for g in product(*(range(i+1) for i in range(n))) if sum(g)==top-L)

def classical(r,B):
    n=len(r); W,T=coord(n)
    rev=[[] for w in W]
    for w,terms in T.items():
        for h,z in terms: rev[h].append((w,z))
    rid={}; ri=[]; ci=[]; dat=[]; col=0
    for h,w0 in enumerate(W):
        s=tuple(int(w0.count(j)>r[j]) for j in range(n))
        for vec in scalar(n,B-sum(s)):
            for a,sg in vec:
                b=tuple(x+y for x,y in zip(a,s))
                for (i,j,t),z in rev[h]:
                    # Delete slot 0, or simultaneously slots 0 and 2.
                    for mask,rem in [(1,(j,t))]+([(5,(j,))] if i==t else []):
                        for k in range(1,b[i]+1):
                            if rem.count(i)>r[i]+3*(b[i]-k): continue
                            key=(k,b[:i]+(b[i]-k,)+b[i+1:],mask,rem)
                            ri.append(rid.setdefault(key,len(rid)))
                            ci.append(col); dat.append(z*sg)
            col+=1
    A=coo_matrix((dat,(ri,ci)),shape=(len(rid),col),dtype=np.int16).tocsr()
    A.eliminate_zeros()
    A=A[np.diff(A.indptr)!=0]
    return col,col-rank(A.toarray())

def partitions(n):
    def go(t,parts):
        if t==n: yield parts; return
        for i in range(len(parts)):
            yield from go(t+1,parts[:i]+[parts[i]+(t,)]+parts[i+1:])
        yield from go(t+1,parts+[(t,)])
    yield from go(0,[])

def lift(n,levels,u,v):
    # One column per partition, internal order starting at each block's minimum,
    # and independent (2,1) mark coordinate on the quotient alphabet of blocks.
    W=coord(n)[0]; X=np.array(levels,dtype=np.int64)*v+u
    inv=np.array([0]+[pow(i,-1,p) for i in range(1,p)])
    chunks=[]
    for blocks in partitions(n):
        g=len(blocks)
        if g<2: continue
        ww,tab=coord(g)
        lab={j:i for i,H in enumerate(blocks) for j in H}
        mark=np.zeros((len(W),len(ww)),np.int16)
        for h,w in enumerate(W):
            for j,z in tab[tuple(lab[i] for i in w)]: mark[h,j]=z
        choices=[]
        for H in blocks:
            vv=[]
            for tail in permutations(H[1:]):
                pref=np.zeros(len(X),np.int64); weight=np.ones(len(X),np.int64)
                for j in (H[0],)+tail:
                    pref=(pref+X[:,j])%p
                    assert np.all(pref)
                    weight=weight*(X[:,j]%p)*inv[pref]%p
                vv.append(weight)
            choices.append(vv)
        for vv in product(*choices):
            weight=np.ones(len(X),np.int64)
            for a in vv: weight=weight*a%p
            chunks.append((weight[:,None,None]*mark[None,:,:]%p).astype(np.int16))
    return np.concatenate(chunks,axis=2)

start=time.monotonic()
for n in (4,5):
    top=n*(n-1)//2
    U=[]
    for B in range(top+1):
        pure,h=classical((2,)*n,B); U.append(h)
        print("unrestricted",n,B,"pure",pure,"classical nullity mod 1009",h,flush=True)
    b=list(permutations(range(n)))
    u=np.array([2+3*j for j in range(n)])
    A=lift(n,b,u,7)
    R=rank(A.reshape(-1,A.shape[-1]))
    print("n",n,"U",U,"sum",sum(U),"partition lift top shape",A.shape,
          "rank",R,"elapsed",round(time.monotonic()-start,1),flush=True)
```
