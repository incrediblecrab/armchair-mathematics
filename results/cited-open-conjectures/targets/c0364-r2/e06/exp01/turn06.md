```python
from itertools import combinations as C
from functools import lru_cache
from collections import Counter
from math import gcd
import time, numpy as np

def lr(a,b,c,cap=4):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    pos={p:k for k,p in enumerate(cells)}
    edges=[(pos.get((i-1,j),-1),pos.get((i,j+1),-1)) for i,j in cells]
    u=[0]*len(b); w=[-1]*(len(cells)+1)
    def dfs(k,lim):
        if k==len(cells): return 1
        up,rt=edges[k]; n=0
        for v in range(w[up]+1,w[rt]+1 if rt>=0 else len(b)):
            if u[v]==b[v] or (v and u[v]>=u[v-1]): continue
            u[v]+=1; w[k]=v; n+=dfs(k+1,lim-n); u[v]-=1
            if n==lim: break
        return n
    return dfs(0,cap)

def constraints(t):
    ids=np.array([i for i in range(18) if t[i//6]>>(i%6)&1]); k=len(ids)
    forms=[]
    for r in range(1,7):
        sub=list(C(range(7),r))
        sh={u:tuple((v-i) for i,v in reversed(list(enumerate(u)))) for u in sub}
        val={u:tuple(7*sum(v<j for v in u)-r*j for j in range(1,7)) for u in sub}
        rows=[val[i]+val[j]+val[tuple(6-v for v in h[::-1])] for i in sub for j in sub for h in sub
              if sum(sh[h])==sum(sh[i])+sum(sh[j]) and lr(sh[i],sh[j],sh[h],2)==1]
        A=np.array(rows)[:,ids]
        assert not np.any(~A.any(axis=1))
        A=np.unique(A[np.any(A<0,axis=1)],axis=0)
        A=A[np.argsort(A.sum(axis=1),kind="stable")]
        keep=np.empty_like(A); m=0
        for row in A:
            if m and np.any(np.all(keep[:m]<=row,axis=1)): continue
            keep[m]=row; m+=1
        forms.extend(keep[:m])
    F=np.array(forms)
    F=np.unique(F//np.gcd.reduce(abs(F),axis=1)[:,None],axis=0)
    return ids,np.vstack((np.eye(k,dtype=int),F[np.argsort(F.sum(axis=1),kind="stable")]))
def indices(b):
    while b:
        m=b&-b; yield m.bit_length()-1; b-=m

def rays(F):
    k=F.shape[1]; V=np.eye(k,dtype=np.int64)
    M=[(1<<k)-1-(1<<j) for j in range(k)]
    for j in range(k,len(F)):
        h=V@F[j]; pos=np.flatnonzero(h>0).tolist(); neg=np.flatnonzero(h<0).tolist()
        zeros=np.flatnonzero(h==0).tolist()
        if not neg:
            for a in zeros: M[a]|=1<<j
            continue
        occ=[0]*j
        for a,z in enumerate(M):
            for f in indices(z): occ[f]|=1<<a
        new=[]; nz=[]; seen={}
        for a in pos:
            for b in neg:
                z=M[a]&M[b]
                if z.bit_count()<k-2: continue
                if z not in seen:
                    g=(1<<len(M))-1
                    for f in indices(z):
                        g &= occ[f]
                        if g.bit_count()==2: break
                    seen[z]=g.bit_count()==2
                if not seen[z]: continue
                v=V[b]*int(h[a])-V[a]*int(h[b])
                v//=np.gcd.reduce(v)
                new.append(v); nz.append(z|(1<<j))
        for a in zeros: M[a]|=1<<j
        V=np.array([V[a] for a in pos+zeros]+new,dtype=np.int64)
        M=[M[a] for a in pos+zeros]+nz
    assert np.all(F@V.T>=0)
    return V

def triang(V,F,order):
    k=V.shape[1]; V=V[order]
    F0=F@V.T
    assert max(map(int,np.max(abs(F0),axis=0)))<10**6
    Z={sum(1<<int(i) for i in np.flatnonzero(row==0)) for row in F0}
    def maximal(sets):
        out=[]
        for z in sorted(set(sets),key=int.bit_count,reverse=True):
            if z and not any((y&z)==z for y in out): out.append(z)
        return out
    Z=maximal(Z)
    @lru_cache(None)
    def pull(R,d):
        if R.bit_count()==d: return 1
        a=R&-R
        faces=maximal((z&R) for z in Z if (z&a)==0)
        assert faces and all(f.bit_count()>=d-1 for f in faces)
        return sum(pull(f,d-1) for f in faces)
    return len(Z),pull((1<<len(V))-1,k),pull.cache_info().currsize

for t in [(21,21,27),(21,21,23),(21,21,30),(21,22,27)]:
    start=time.monotonic(); ids,F=constraints(t); V=rays(F); J=ids%6+1
    V=V*np.where((V@J)%7==0,1,7)[:,None]
    print("pattern",t,"dim",len(ids),"inequalities",len(F),"rays",len(V),
          "primitive lattice-ray weights",sorted(Counter(map(int,V.sum(axis=1))).items()),
          "DD seconds",round(time.monotonic()-start,2),flush=True)
    tight=np.count_nonzero(F@V.T==0,axis=0)
    for order in [np.lexsort((-tight,V.sum(axis=1))),np.lexsort((V.sum(axis=1),-tight))]:
        print("facets, simplices, distinct recursive faces",triang(V,F,order),
              "elapsed",round(time.monotonic()-start,2),flush=True)
```
