```python
from itertools import permutations, product, combinations
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix

p = 1009

def wall(n):
    W = [(a,b,c) for a,b in combinations(range(n),2) for c in (a,b)]
    W += [w for a,b,c in combinations(range(n),3) for w in ((a,b,c),(a,c,b))]
    ix = {w:i for i,w in enumerate(W)}
    def terms(a,b,c):
        if a == b: return ()
        i,j = sorted((a,b)); s = 1 if a<b else -1
        if c<i: return ((ix[c,j,i],s),(ix[c,i,j],-s))
        return ((ix[i,j,c],s),)
    perms = list(permutations(range(n))); pos = {w:i for i,w in enumerate(perms)}
    rows=[]; cols=[]; vals=[]; nr=0
    for t,pi in enumerate(perms):
        for i in range(n-1):
            a,b = pi[i:i+2]
            if a>b: continue
            t2 = pos[pi[:i]+(b,a)+pi[i+2:]]
            for j,w in enumerate(W):
                if b not in w: continue
                collapsed = terms(*(a if h==b else h for h in w))
                for h,z in ((j,1),)+tuple((h,-s) for h,s in collapsed):
                    for k,sign in ((t,1),(t2,-1)):
                        rows.append(nr); cols.append(k*len(W)+h); vals.append(z*sign)
                nr+=1
    return perms,coo_matrix((vals,(rows,cols)),shape=(nr,len(perms)*len(W)),dtype=np.int32).tocsr()

def modular_kernel(A):
    piv={}; inv=[0]+[pow(i,-1,p) for i in range(1,p)]
    for i in range(A.shape[0]):
        l,h=A.indptr[i:i+2]
        row={int(j):int(v)%p for j,v in zip(A.indices[l:h],A.data[l:h]) if v%p}
        while row:
            j=max(row); a=row[j]
            if j not in piv:
                piv[j]={k:v*inv[a]%p for k,v in row.items()}
                break
            for k,v in piv[j].items():
                t=(row.get(k,0)-a*v)%p
                if t: row[k]=t
                else: row.pop(k,None)
    free=sorted(set(range(A.shape[1]))-piv.keys())
    K=np.zeros((A.shape[1],len(free)),np.int32)
    K[free,np.arange(len(free))]=1
    for j in sorted(piv):
        r=piv[j]; ix=np.array([k for k in r if k!=j],np.int32)
        K[j]=(-np.array([r[k] for k in ix],np.int64)@K[ix])%p
    return K,free

def detmod(A):
    a=A.copy()%p; d=1
    for j in range(len(a)):
        v=np.flatnonzero(a[j:,j])
        if not len(v): return 0
        i=int(v[0])+j
        if i!=j: a[[i,j]]=a[[j,i]]; d=-d
        d=d*int(a[j,j])%p
        z=a[j,j:]*pow(int(a[j,j]),-1,p)%p
        a[j+1:,j:]=(a[j+1:,j:]-a[j+1:,j,None]*z)%p
    return d%p

for n in (4,5):
    perms,A=wall(n)
    K,free=modular_kernel(A)
    remain=np.arange(len(free)); scale=np.zeros(len(free),np.int32); maxentry=0
    # An integer residual check, not a reconstruction heuristic: on the free
    # coordinates the accepted columns form a nonzero diagonal over Q.
    for d in range(1,151):
        if not len(remain): break
        L=(d*K[:,remain]+p//2)%p-p//2
        ok=~np.any(A@L,axis=0)
        if ok.any():
            maxentry=max(maxentry,int(abs(L[:,ok]).max()))
            scale[remain[ok]]=d
        remain=remain[~ok]
    print("n",n,"wall shape",A.shape,"modular rank",A.shape[1]-len(free),
          "verified independent rational kernel vectors",np.count_nonzero(scale),
          "scale histogram",sorted(Counter(scale).items()),"max integer coefficient",maxentry,flush=True)
    for u,v in [(np.ones(n,dtype=int),1),(2+3*np.arange(n),7)]:
        X=u+v*np.array(perms); E=np.ones((len(perms),len(perms)),np.int64)
        for t,pi in enumerate(perms):
            pref=np.zeros(len(X),np.int64)
            for j in pi:
                pref=(pref+X[:,j])%p
                E[:,t]=E[:,t]*X[:,j]*np.array([pow(int(x),-1,p) for x in pref])%p
        print("top scalar det mod 1009, u,v",tuple(u),v,detmod(E),flush=True)
```
