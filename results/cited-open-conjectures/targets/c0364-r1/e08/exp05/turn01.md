```python
from collections import Counter
from functools import lru_cache
from pathlib import Path
from tempfile import mkdtemp
import sys

work = Path(mkdtemp(prefix="lr_midpoint_"))
module = r'''
from functools import lru_cache

A = ((2,2,1,1,0,0,0,0), (3,2,2,1,1,1,0,0), (4,3,3,2,1,1,1,1))

@lru_cache(None)
def parts(s, n, hi=None):
    if n == 0:
        return ((),) if s == 0 else ()
    if hi is None:
        hi = s
    return tuple((x,) + t for x in range(min(s,hi), (s+n-1)//n-1, -1)
                 for t in parts(s-x,n-1,x))

def add(a,b,k=1):
    return tuple(tuple(x+k*y for x,y in zip(p,q)) for p,q in zip(a,b))

def W(t):
    l,m,v=t
    return l[1]+m[0]-v[1]

def lr(t, cap=None, words=False):
    l,m,v=t
    if not words and sum(l)<sum(m):
        l,m=m,l
    n=len(l)
    zero=[] if words else 0
    if sum(l)+sum(m)!=sum(v) or any(x>z or y>z for x,y,z in zip(l,m,v)):
        return zero
    delta=0
    for i in range(n):
        delta+=l[i]+m[i]-v[i]
        if delta<0:
            return zero
    for i in range(n):
        for j in range(n):
            k=i+j
            if k<n and v[k]>l[i]+m[j]:
                return zero
            if k>=n-1 and v[k-n+1]<l[i]+m[j]:
                return zero
    cells=[(i,j) for i in range(n) for j in range(v[i],l[i],-1)]
    index={p:k for k,p in enumerate(cells)}
    top=[index.get((i-1,j),-1) for i,j in cells]
    right=[index.get((i,j+1),-1) for i,j in cells]
    h=sum(z>0 for z in m)
    bounds=[]
    for i,j in cells:
        depth=0
        while i+depth+1<n and l[i+depth+1]<j<=v[i+depth+1]:
            depth+=1
        bounds.append(min(i,h-1-depth))
    used=[0]*n
    w=[0]*len(cells)
    found=[]
    total=0
    def visit(k):
        nonlocal total
        if k==len(cells):
            total+=1
            if words:
                found.append(tuple(x+1 for x in w))
            return cap is not None and total>=cap
        lo=w[top[k]]+1 if top[k]>=0 else 0
        hi=min(bounds[k],w[right[k]]) if right[k]>=0 else bounds[k]
        for j in range(lo,hi+1):
            if used[j]>=m[j] or (j and used[j]>=used[j-1]):
                continue
            w[k]=j
            used[j]+=1
            stop=visit(k+1)
            used[j]-=1
            if stop:
                return True
        return False
    visit(0)
    return found if words else total

def endpoints(s):
    # e=A+2D: the seed has the minimum adjacent gaps and last
    # parts in its componentwise parity class. Normalize l8=m8=0.
    for ls in range(s+1):
        for p0 in parts(ls,7):
            p=p0+(0,)
            for q0 in parts(s-ls,7):
                q=q0+(0,)
                for r in parts(s,8):
                    if r[1]==p[1]+q[0]+1:
                        D=(p,q,r)
                        yield add(A,D,2),add(A,D)
'''
(work/"midpoint.py").write_text(module)
sys.path.insert(0,str(work))
from midpoint import A,W,lr,endpoints

seed_words=lr(A,words=True)
def projection(w):
    cuts=[0]
    for l,v in zip(A[0],A[2]):
        cuts.append(cuts[-1]+v-l)
    return tuple(w[cuts[i-1]:cuts[i]].count(j) for i,j in ((5,2),(4,3),(3,2)))
proj=[projection(w) for w in seed_words]
import sympy as sp
det=sp.Matrix([[a-b for a,b in zip(p,proj[0])] for p in proj[1:]]).det()
print("workspace",work,"seed W",W(A),"words",["".join(map(str,w)) for w in seed_words],
      "projections",proj,"det",det,flush=True)
assert len(seed_words)==4 and abs(det)==1

best=None
allhist=Counter()
for s in range(11):
    tested=feasible=0
    hist=Counter()
    for e,C in endpoints(s):
        tested+=1
        if lr(e,1)==0:
            continue
        feasible+=1
        assert W(e)==0 and W(C)==1
        f=lr(C,12)
        hist[f]+=1
        if best is None or f<best[0]:
            best=(f,e,C)
        if f<=3:
            witness=lr(C,words=True)
            print("SMALL",e,C,"midpoint words",witness,"endpoint word",lr(e,1,True),flush=True)
            if f==3:
                raise SystemExit("Counterexample: 4 affinely independent translates at 2C imply F(16)>=165.")
    allhist.update(hist)
    print("increment",s,"W0",tested,"feasible",feasible,"midpoint counts (12 means >=12)",dict(sorted(hist.items())),flush=True)
print("combined",dict(sorted(allhist.items())),"minimum example",best,flush=True)
if best and best[0]<12:
    print("minimum example exact endpoint and midpoint counts",lr(best[1]),lr(best[2]))
```
