```python
from pathlib import Path
from tempfile import mkdtemp
import itertools, time

work = Path(mkdtemp(prefix="lr_unit_", dir=".")).resolve()
print("WORK", work, flush=True)
src = r'''
from itertools import product, combinations
from functools import lru_cache
import numpy as np

def flows(d):
    # x[i,j] is the number of copies of letter i delayed until row j, i<j.
    # At cut k the open intervals [i,j) have total multiplicity d[k].
    n=len(d)+1
    x=np.zeros((n,n),dtype=np.int16)
    def visit(k,opened):
        if k==n-1:
            x[:k,k]=opened
            yield x.copy()
            return
        for keep in product(*(range(v+1) for v in opened)):
            born=d[k]-sum(keep)
            if born<0: continue
            x[:k,k]=[u-v for u,v in zip(opened,keep)]
            yield from visit(k+1,keep+(born,))
    yield from visit(0,())

def demands(X):
    # Column strictness and the lattice-word inequalities, respectively.
    m,n,_=X.shape
    A=np.zeros((m,n-1),dtype=np.int16)
    B=A.copy()
    row=np.cumsum(X,axis=1,dtype=np.int16)
    tail=np.cumsum(X[:,:,::-1],axis=2,dtype=np.int16)[:,:,::-1]
    for i in range(n-1):
        for k in range(i+1):
            t=row[:,k,i+1]-(row[:,k-1,i] if k else 0)
            A[:,i]=np.maximum(A[:,i],t)
        for j in range(i+1,n):
            t=tail[:,i,j]-(tail[:,i+1,j+1] if j+1<n else 0)
            B[:,i]=np.maximum(B[:,i],t)
    return np.concatenate([A,B],axis=1)

@lru_cache(None)
def lr(L,M,N,limit=2):
    if sum(L)+sum(M)!=sum(N) or any(l>v for l,v in zip(L,N)): return 0
    cells=[(r,c) for r in range(len(N)) for c in range(N[r]-1,L[r]-1,-1)]
    tab={}; used=[0]*len(M)
    def rec(k):
        if k==len(cells): return 1
        r,c=cells[k]; ans=0
        for s in range(tab.get((r-1,c),-1)+1,min(r,tab.get((r,c+1),len(M)-1))+1):
            if used[s]==M[s] or (s and used[s]>=used[s-1]): continue
            used[s]+=1; tab[r,c]=s
            ans+=rec(k+1)
            del tab[r,c]; used[s]-=1
            if ans>=limit: return limit
        return ans
    return rec(0)

@lru_cache(None)
def horns(n=8):
    dirs=[]; Ks=[]; levels=[]; triples=[]
    for r in range(1,n):
        S=list(combinations(range(n),r))
        P={s:tuple((v-i) for i,v in reversed(list(enumerate(s)))) for s in S}
        by={}
        for s in S: by.setdefault(sum(P[s]),[]).append(s)
        pref={s:np.array([sum(v<=i for v in s) for i in range(n-1)]) for s in S}
        for I in S:
            for J in S:
                for K in by.get(sum(P[I])+sum(P[J]),()):
                    if lr(P[I],P[J],P[K])!=1: continue
                    dirs.append(np.r_[pref[I]-pref[K],pref[J]-pref[K]])
                    Ks.append([int(i in K) for i in range(n)])
                    levels.append(r); triples.append((I,J,K))
    D=np.array(dirs,dtype=np.int16)
    assert np.min(D)>=0
    return D,np.array(Ks,dtype=np.int16),np.array(levels),triples

def boundary(d,g):
    h=len(d)
    a,b=g[:h],g[h:]
    L=tuple(sum(a[i:]) for i in range(h+1))
    M=tuple(sum(b[i:]) for i in range(h+1))
    dd=(0,)+tuple(d)+(0,)
    N=tuple(L[i]+M[i]+dd[i]-dd[i+1] for i in range(h+1))
    return L,M,N

def tableau(x,M):
    t=x.copy()
    for i in range(len(M)): t[i,i]=M[i]-sum(map(int,x[i]))
    return tuple(tuple(i+1 for i in range(len(M)) for _ in range(int(t[i,j])))
                 for j in range(len(M)))

def sidecost(g):
    run=0; cost=0
    for v in g:
        run=0 if v else run+1
        cost+=run
    return cost
'''
(work/"unit.py").write_text(src)
import sys
sys.path.insert(0,str(work))
from unit import *
D,K,r,H=horns()
print("proper coefficient-one Horn inequalities",len(H),flush=True)
assert len(H)==8499
for d in [(1,2,2,4,2,2,1),(1,2,2,2,2,4,1),(1,2,3,4,3,2,1),
          (1,2,2,2,2,2,4)]:
    start=time.monotonic()
    X=np.stack(list(flows(d)))
    V=demands(X)
    assert np.all(V<=np.tile(d,2)) and np.all(V>=0)
    # Independent LR-rule check at deterministic gap vectors with positive
    # coefficient small enough to count, including leading plateaus.
    rng=np.random.default_rng(413)
    checked=0; modes=set()
    for trial in range(240):
        g=rng.integers(0,np.tile(d,2)+1)
        if trial%3==0: g[0]=g[7]=0
        L,M,N=boundary(d,tuple(map(int,g)))
        if min(N)<0 or any(i<j for i,j in zip(N,N[1:])): continue
        ids=np.flatnonzero(np.all(V<=g,axis=1))
        c=lr(L,M,N,5)
        assert c==min(5,len(ids)),(d,g,L,M,N,c,len(ids))
        checked+=1
        modes.add((int(g[0]>0),int(g[7]>0)))
        if checked>=10 and (0,0) in modes: break
    print(d,"flows",len(X),"distinct gap demands",len(np.unique(V,axis=0)),
          "independent checks",checked,"leading modes",sorted(modes),
          "seconds",round(time.monotonic()-start,2),flush=True)
```
