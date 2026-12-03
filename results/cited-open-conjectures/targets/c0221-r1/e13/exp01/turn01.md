```python
import tempfile, pathlib, sys
work = pathlib.Path(tempfile.mkdtemp(prefix="g35-three-"))
(work/"sector.py").write_text(r'''
from itertools import permutations
from functools import lru_cache
import numpy as np

P = 65537
rho = (0,0,1,2,1)
group = ((0,1,2,3,4), (1,0,2,3,4), (0,1,4,3,2), (1,0,4,3,2))
shapes = [(16-b-c,b,c) for c in range(1,6) for b in range(c,(16-c)//2+1)]
@lru_cache(None)
def comps(n,r):
    if r==1: return ((n,),)
    return tuple((i,)+t for i in range(n+1) for t in comps(n-i,r-1))
def levels(k):
    return [tuple(x+3*y for x,y in zip(rho,u)) for u in comps(4-k,5)]
def perm(a,g): return tuple(a[i] for i in g)
def reps(k): return [a for a in levels(k) if a==min(perm(a,g) for g in group)]
def sign(i,s): return (-1 if i&1 else 1)*(s if i&2 else 1)

@lru_cache(None)
def strips(lam,n):
    a,b,c=lam
    return tuple((a-i,b-j,c-(n-i-j)) for i in range(min(n,a-b)+1)
                 for j in range(min(n-i,b-c)+1) if 0<=n-i-j<=c)
@lru_cache(None)
def kostka(lam,a):
    if not a: return int(lam==(0,0,0))
    return sum(kostka(mu,a[:-1]) for mu in strips(lam,a[-1]))

@lru_cache(None)
def chars(k,s):
    # Character in row variables of sign projection on legal columns
    # (and one extra independent Sym^(3k) factor if k>0).
    total=np.zeros((17,17),dtype=np.int64)
    for a in levels(k):
        for ig,g in enumerate(group):
            if a!=perm(a,g): continue
            cycles=[(a[j],1+(g[j]!=j)) for j in range(5) if j<=g[j]]
            if k: cycles.append((3*k,1))
            ch=np.zeros_like(total)
            ch[0,0]=1
            for d,e in cycles:
                nxt=np.zeros_like(ch)
                for x,y,z in comps(d,3):
                    i,j=e*x,e*y
                    nxt[i:,j:]+=ch[:17-i,:17-j]
                ch=nxt
            total+=sign(ig,s)*ch
    assert (total%4==0).all()
    return total//4
def dim(k,s,lam):
    ch=chars(k,s)
    ret=0
    for v in permutations((2,1,0)):
        i,j,h=[lam[t]+2-t-v[t] for t in range(3)]
        if min(i,j,h)>=0:
            ret+=(-1)**sum(v[x]<v[y] for x in range(3) for y in range(x+1,3))*int(ch[i,j])
    return ret
''')
sys.path.insert(0,str(work))
from sector import *
print("workspace",work)
print("lambda       target(+,-)    legal source totals(+,-)   max local target Kostka")
for lam in shapes:
    t=tuple(dim(0,s,lam) for s in (1,-1))
    u=tuple(sum(dim(k,s,lam) for k in range(1,5)) for s in (1,-1))
    print(lam,t,u,max(kostka(lam,a) for a in reps(0)))
```
