```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, eye

# The seven doubled points form an affine frame for their hyperplane H.
# Classify ALL sixteen singles into H, H+v, H-v. Keep the three separate
# fiber sizes even inside each subset-sum distribution. For selections
# with equally many + and - modulo 3, there is a UNIQUE augmented
# completion by core coefficients y in {0,1,2}^7: the seven augmented
# doubled points are a basis of the augmented core hyperplane.
# If k+sum(y)=15, the completion is forbidden.
start=monotonic()
V=np.indices((3,)*7,dtype=np.int8).reshape(7,-1).T
types=sorted({tuple(np.bincount(v,minlength=3)) for v in V})
T=np.array(types,int)
ids=np.array([types.index(tuple(np.bincount(v,minlength=3))) for v in V])
freq=np.bincount(ids)
represent=V[[np.flatnonzero(ids==i)[0] for i in range(len(T))]]
phase=V@represent.T%3
K=np.stack([np.stack([np.bincount(ids[phase[:,i]==z],minlength=len(T))
                      for z in range(3)],axis=1) for i in range(len(T))],axis=1)
assert np.all(K.sum(2)==freq[:,None])
# For a row of K the normal vector ranges over all labeled assignments
# of a fixed color histogram on the core, not all projective directions.
norms=[i for i,p in enumerate(types) if list(p)==sorted(p) and max(p)<7]
cap5=(16,16,16,16,15,13,10,8)
cap6=(16,16,16,16,16,16,15,12)

@lru_cache(None)
def hists(n):
    return np.array([(n-i-j,i,j) for i in range(n+1) for j in range(n-i+1)],int)

@lru_cache(None)
def lf(n):
    L=[]
    for h in hists(n):
        f=np.zeros((n+1,3),np.int32)
        f[0,0]=1
        for t,m in enumerate(h):
            for _ in range(m): f[1:]+=np.roll(f[:-1],t,axis=1)
        L.append(f)
    return np.array(L)

def conv(a,b):
    return np.stack([sum(a[:,u]*b[:,(t-u)%3] for u in range(3)) for t in range(3)],axis=1)

@lru_cache(None)
def gauge(n):
    a=hists(n); ix={tuple(v):i for i,v in enumerate(a)}
    return np.array([[ix[tuple(np.roll(v,shift))] for v in a] for shift in range(3)])

def check(ns,limit=9):
    # ns=(in core hyperplane, outside +, outside -).
    c,a,b=ns
    profiles=[]
    for k in product(*(range(v+1) for v in ns)):
        if not 1<=sum(k)<=8 or (k[1]-k[2])%3: continue
        if sum(k)==8 and k>tuple(u-v for u,v in zip(ns,k)): continue
        fits=np.flatnonzero(((T[:,1]+2*T[:,2]+sum(k))%3==0)&
             ~np.isin(T[:,1]+2*T[:,2]+sum(k),[3,15,27]))
        # W from H cannot coincide with or form a cap triple with two
        # of the e_i. These constraints affect individual simple points.
        if k==(1,0,0):
            fits=[j for j in fits if types[j] not in ((6,0,1),(5,2,0))]
        profiles.append((k,np.asarray(fits,int),int(np.prod([comb(u,v) for u,v in zip(ns,k)]))))
    lower=[]; upper=[]
    def alloc(hi):
        i=len(upper); upper.extend(map(int,hi)); return np.arange(i,len(upper))
    mids=[alloc([N]*len(s)) for k,s,N in profiles]
    rows=[]; rhs=[]
    def row(cols,vals,y):
        cols=np.asarray(cols); vals=np.asarray(vals)
        take=np.flatnonzero(vals)
        rows.append((cols[take],vals[take])); rhs.append(int(y))
    for (k,s,N),ii in zip(profiles,mids):
        row(ii,np.ones(len(ii),int),N)
    moments={}
    for i in norms:
        p=T[i]
        h,z,w=np.indices(tuple(len(hists(n)) for n in ns),dtype=np.int32).reshape(3,-1)
        H,A,B=[hists(n)[j] for n,j in zip(ns,(h,z,w))]
        ok=(2*(p[1]-p[2])+H[:,1]-H[:,2]+A[:,1]-A[:,2]+B[:,1]-B[:,2])%3==0
        ok&=(H<=np.array([cap5[v] for v in p])).all(1)
        # One free extension of a normal off H. Changing that extension
        # rotates the two outside histograms by opposite amounts.
        g1,g2=gauge(a),gauge(b)
        for t in (1,2):
            ok&=(z*len(hists(b))+w<=g1[t,z]*len(hists(b))+g2[-t,w])
        h,z,w=h[ok],z[ok],w[ok]
        H,A,B=H[ok],A[ok],B[ok]
        if not len(h): return "empty mandatory normal block",None
        yi=alloc([freq[i]]*len(h))
        row(yi,np.ones(len(h),int),freq[i])
        for (k,s,N),ii in zip(profiles,mids):
            P=conv(conv(lf(c)[h,k[0]],lf(a)[z,k[1]]),lf(b)[w,k[2]])
            for t in (0,1):
                row(np.r_[yi,ii],np.r_[P[:,(-t)%3],-K[i,s,t]],0)
        # Sum over the 364 projective directions on the common H. Equal-
        # class moments in a single fiber are invariant under tag gauges.
        multiplicity=len(set(__import__('itertools').permutations(p)))
        for layer,D in enumerate((H,A,B)):
            for t in (2,3):
                if ns[layer]<t: continue
                val=(D*(D-1)//2 if t==2 else D*(D-1)*(D-2)//6).sum(1)
                moments.setdefault((layer,t),[]).append((yi,multiplicity*val))
        for t in (1,2):
            if c==0 or (t==1 and c<2): continue
            val=(H*(H-1)//2*p if t==1 else H*(p*(p-1)//2)).sum(1)
            moments.setdefault(("mixed",t),[]).append((yi,multiplicity*val))
    for key,blocks in moments.items():
        name,t=key
        if name=="mixed":
            target=6*comb(7,t)*comb(c,3-t)*40
        else:
            target=6*comb(ns[name],t)*((3**(7-t)-1)//2)
        row(np.concatenate([v for v,w in blocks]),np.concatenate([w for v,w in blocks]),target)
    rr=np.repeat(np.arange(len(rows)),[len(i) for i,v in rows])
    A=coo_matrix((np.concatenate([v for i,v in rows]),
                 (rr,np.concatenate([i for i,v in rows]))),shape=(len(rows),len(upper)),dtype=np.int64).tocsr()
    rhs=np.array(rhs,np.int64); upper=np.array(upper,np.int64)
    sc=np.maximum(1,np.maximum(np.asarray(abs(A).max(axis=1).toarray()).ravel(),abs(rhs)))
    M=A.multiply(1/sc[:,None]).tocsr()
    # Turn every numerical separation into an exact box certificate.
    # Limit the more expensive systems rather than treating timeouts as exclusions.
    z=linprog(np.zeros(len(upper)),A_eq=M,b_eq=rhs/sc,bounds=list(zip(np.zeros(len(upper)),upper)),
              method="highs",options={"time_limit":limit})
    info=(A.shape,A.nnz)
    if z.success: return "relaxation open",info
    if z.status!=2: return "solver limit",info
    mat=hstack((-M.T,-eye(len(upper))),format="csr")
    dual=linprog(np.r_[rhs/sc,upper],A_ub=mat,b_ub=np.zeros(len(upper)),
                 bounds=[(-1,1)]*len(rhs)+[(0,None)]*len(upper),
                 method="highs",options={"time_limit":limit+2})
    if not dual.success: return "dual limit",info
    den=10**12
    mult=np.rint(dual.x[:len(rhs)]*(den/sc)).astype(np.int64)
    assert sum(abs(int(t))*int(u) for t,u in zip(mult,sc))<2**62
    low=sum(min(int(t),0)*int(u) for t,u in zip(A.T@mult,upper))
    gap=int(mult@rhs)-low
    return ("exact exclusion" if gap<0 else "uncertified"),(gap,den,info)

cases=sorted({(c,a,16-c-a) for c in range(13) for a in range(17-c)
              if a>=16-c-a and (2*7+c-a)%3==0 and (a-(16-c-a))%3==0},
             key=lambda v: np.prod([len(hists(n)) for n in v]))
print("all allocations, outside layers unordered",len(cases),cases,flush=True)
d=Counter(); remaining=[]
for j,case in enumerate(cases):
    if monotonic()-start>246:
        remaining.extend(cases[j:]); break
    ans,detail=check(case,5 if max(case)<11 else 9)
    d[ans]+=1
    if ans not in ("exact exclusion","empty mandatory normal block"): remaining.append(case)
    print(case,ans,detail,"seconds",round(monotonic()-start,1),flush=True)
print("totals",dict(d),"unexcluded",remaining,flush=True)
```
