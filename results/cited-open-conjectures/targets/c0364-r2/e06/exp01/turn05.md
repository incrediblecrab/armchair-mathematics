```python
from itertools import combinations as C, product
from functools import lru_cache
from collections import Counter
import ctypes.util, shutil, numpy as np, time
print("exact cone tools",[(x,shutil.which(x),ctypes.util.find_library(x)) for x in
                          ("normaliz","Normaliz","4ti2-zsolve","zsolve","cddgmp","ppl","isl","z3")],flush=True)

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
H=[]
for r in range(1,7):
    sub=list(C(range(7),r))
    sh={u:tuple((v-i) for i,v in reversed(list(enumerate(u)))) for u in sub}
    val={u:tuple(7*sum(v<j for v in u)-r*j for j in range(1,7)) for u in sub}
    H.append(np.array([val[i]+val[j]+val[tuple(6-v for v in k[::-1])]
                       for i in sub for j in sub for k in sub
                       if sum(sh[k])==sum(sh[i])+sum(sh[j]) and lr(sh[i],sh[j],sh[k],2)==1],dtype=np.int16))
def abc(ids,g):
    v=[0]*18
    for j,y in zip(ids,g): v[j]=int(y)
    a,b,c=[tuple(sum(v[i+j:i+6]) for j in range(7)) for i in (0,6,12)]
    q,r=divmod(sum(a+b+c),7)
    return None if r else (a,b,tuple(q-x for x in c[::-1]))
def small(t,limit=11):
    ids=np.array([i for i in range(18) if t[i//6]>>(i%6)&1]); k=len(ids)
    F=[]
    for hh in H:
        A=hh[:,ids]
        assert not np.any(~A.any(axis=1))
        A=np.unique(A[np.any(A<0,axis=1)],axis=0)
        A=A[np.argsort(A.sum(axis=1),kind="stable")]
        keep=np.empty_like(A); m=0
        for row in A:
            if m and np.any(np.all(keep[:m]<=row,axis=1)): continue
            keep[m]=row; m+=1
        F.extend(keep[:m])
    F=np.array(F)
    J=ids%6+1
    print("pattern",t,"pre-facets",len(F),flush=True)
    seeds=[]; blockers={}; binary=0; best=None; bests={}
    for n in range(1,limit+1):
        for bars in C(range(n+k-1),k-1):
            g=tuple(b-a-1 for a,b in zip((-1,)+bars,bars+(n+k-1,)))
            if sum(x*y for x,y in zip(g,J))%7: continue
            a=abc(ids,g)
            if lr(*a)<4: continue
            h=F@g
            assert np.all(h>=0) and np.all(h%7==0)
            s=np.r_[g,h//7]
            lit=tuple((int(i),int(s[i])) for i in np.flatnonzero(s>1))
            blockers.setdefault(lit,g)
            seeds.append((g,lit))
            if max(g)==1: binary+=1
            key=(len(lit),sum(v-1 for i,v in lit),g)
            if best is None or key<best: best=key
            if n not in bests or key<bests[n]: bests[n]=key
        print("weight",n,"accumulated four-seeds",len(seeds),"best",bests.get(n),flush=True) if n>=8 else None
    LL=sorted(blockers,key=lambda z:(len(z),z))
    keep=[]
    for L in LL:
        X=set(L)
        if any(all(any(i==j and u<=v for j,v in X) for i,u in K) for K in keep): continue
        keep.append(L)
    print("binary",binary,"all",len(seeds),"subsumption-minimal blockers",len(keep),
          "shortest",[(K,blockers[K]) for K in keep[:2]],flush=True)
    return ids,F,keep,blockers
st=time.monotonic()
ids,F,keep,blk=small((21,21,27),10)
print("sec",round(time.monotonic()-st,2))
```
