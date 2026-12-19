```python
from pathlib import Path
import ctypes.util, importlib.util, shutil
for p in ("PyNormaliz","islpy","z3","ppl","sage","cdd"):
    print(p, bool(importlib.util.find_spec(p)))
for p in ("normaliz","Normaliz","isl","z3","ppl","gmp"):
    print("library", p, ctypes.util.find_library(p))
for p in ("normaliz","Normaliz","4ti2-zsolve","z3"):
    print("executable", p, shutil.which(p))

src = r'''
import itertools as it
import numpy as np
from functools import lru_cache

N = 6
def lr(a,b,c,cap=4):
    n=len(c)
    a=tuple(a)+(0,)*(n-len(a))
    b=tuple(b)+(0,)*(n-len(b))
    if sum(a)+sum(b)!=sum(c) or any(u>v for u,v in zip(a,c)): return 0
    cells=[(r,j) for r in range(n) for j in range(c[r]-1,a[r]-1,-1)]
    grid=[[0]*v for v in c]
    used=[0]*n
    def rec(k,lim):
        if k==len(cells): return 1
        r,j=cells[k]
        lo=grid[r-1][j] if r else 0
        hi=grid[r][j+1] if j+1<c[r] else r+1
        s=0
        for v in range(lo,hi):
            if used[v]==b[v] or (v and used[v]>=used[v-1]): continue
            used[v]+=1; grid[r][j]=v+1
            s+=rec(k+1,lim-s)
            used[v]-=1
            if s==lim: break
        return s
    return rec(0,cap)

def horn():
    rows=[]
    for r in range(1,6):
        sets=list(it.combinations(range(6),r))
        tau={i:tuple(x-j for j,x in reversed(list(enumerate(i)))) for i in sets}
        co={i:tuple(6*sum(x<=k for x in i)-r*(k+1) for k in range(5)) for i in sets}
        for i,j,k in it.product(sets,repeat=3):
            if sum(tau[i])+sum(tau[j])!=sum(tau[k]): continue
            if lr(tau[i],tau[j],tau[k],2)!=1: continue
            h=tuple(5-x for x in k[::-1])
            rows.append(co[i]+co[j]+co[h])
    return np.array(sorted(set(rows)),dtype=np.int32)
H=horn()
wt=np.array([1,2,3,4,5]*3,dtype=np.int32)

def parts(x):
    p=[tuple(sum(z[i:]) for i in range(6)) for z in [x[:5],x[5:10],x[10:]]]
    total=sum(map(sum,p)); assert total%6==0
    t=total//6
    return p[0],p[1],tuple(t-a for a in p[2][::-1])

def loss(mask):
    l=s=0
    for i in range(5):
        if mask>>i&1: l=0
        else: l+=1; s+=l
    return s
def rev(m): return int(f'{m:05b}'[::-1],2)
def faces(d):
    return [f for f in it.combinations_with_replacement(range(32),3)
            if sum(map(loss,f))==10-d and f<=tuple(sorted(map(rev,f)))]
def indices(f):
    return [5*j+i for j,m in enumerate(f) for i in range(5) if m>>i&1]
def small(f,e):
    ii=indices(f)
    base=np.zeros(15,dtype=np.int32); base[ii]=1
    for s in range(e+1):
        for add in it.combinations_with_replacement(ii,s):
            x=base.copy()
            for j in add: x[j]+=1
            if wt@x%6==0 and (H@x>0).all():
                yield tuple(map(int,x))
'''
Path("rank6_ktt.py").write_text(src)
exec(src)
print("distinct proper Horn rows:",len(H))
for d in range(6,11):
    ff=faces(d); hist=[0]*5; covered=0; first=None
    for f in ff:
        found=False
        for x in small(f,1):
            abc=parts(x); v=lr(*abc)
            hist[v]+=1; found=True
            if first is None or v<first[0]: first=(v,f,abc)
        covered+=found
    print("d, face orbits, orbits sampled, capped histogram 0..4, example:",d,len(ff),covered,hist,first,flush=True)
```
