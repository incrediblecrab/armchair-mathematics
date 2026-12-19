```python
from pathlib import Path
import tempfile, shutil, importlib.util, sys

work = Path(tempfile.mkdtemp(prefix="ktt3311-"))
module = r'''
from itertools import combinations, permutations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import numpy as np

def lr(lam, mu, nu, cap=None):
    """Count LR reading words, traversing each skew row from right to left."""
    n = max(map(len, (lam, mu, nu)))
    a,b,c = (tuple(p)+(0,)*(n-len(p)) for p in (lam,mu,nu))
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return 0
    cells = [(i,j) for i in range(n) for j in range(c[i]-1,a[i]-1,-1)]
    idx = {s:k for k,s in enumerate(cells)}
    up = [idx.get((i-1,j),-1) for i,j in cells]
    right = [idx.get((i,j+1),-1) for i,j in cells]
    word = [0]*len(cells)
    used = [0]*n
    ans = 0
    def rec(k):
        nonlocal ans
        if k==len(cells):
            ans+=1
            return
        i,j=cells[k]
        lo = 0 if up[k]<0 else word[up[k]]+1
        hi = i if right[k]<0 else min(i,word[right[k]])
        for v in range(lo,hi+1):
            if used[v]==b[v] or (v and used[v]==used[v-1]):
                continue
            word[k]=v
            used[v]+=1
            rec(k+1)
            used[v]-=1
            if cap is not None and ans>=cap:
                return
    rec(0)
    return ans

N=8
orders=sorted(set(permutations((3,3,1,1))))
P=[tuple(np.cumsum(o)[:-1].tolist()) for o in orders]
rev=[orders.index(o[::-1]) for o in orders]
types=[s for s in combinations_with_replacement(range(6),3)
       if s<=tuple(sorted(rev[i] for i in s))]
def part(I):
    return tuple(i-k for k,i in reversed(list(enumerate(I))))
def dual(I):
    return tuple(7-i for i in reversed(I))

@lru_cache(None)
def horns():
    rows=[]
    for r in range(1,8):
        S=list(combinations(range(8),r))
        ps={i:part(i) for i in S}
        weights={i:sum(ps[i]) for i in S}
        for I,J,L in combinations_with_replacement(S,3):
            if weights[I]+weights[J]+weights[L]!=r*(8-r):
                continue
            if lr(ps[I],ps[J],ps[dual(L)],cap=2)==1:
                rows.extend(sorted(set(permutations((I,J,L)))))
    return tuple(rows)

def drops_to_part(p,x):
    return tuple(sum(int(v) for j,v in zip(p,x) if i<j) for i in range(8))

def boundary(s,x):
    a,b,h=(drops_to_part(P[k],x[3*i:3*i+3]) for i,k in enumerate(s))
    T=sum(a)+sum(b)+sum(h)
    if T%8: return None
    d=T//8
    return a,b,tuple(d-i for i in h[::-1])

@lru_cache(None)
def normals(s):
    # Work in nine ordinary drop coordinates. Rows below are 8 times
    # Horn slack, reduced by their gcd (only the sign is used here).
    hs=horns()
    w=np.array(sum((P[k] for k in s),()))
    Q=[]
    for ax,k in enumerate(s):
        vals={I:tuple(sum(i<j for i in I) for j in P[k]) for I in set(h[ax] for h in hs)}
        Q.append(np.array([vals[h[ax]] for h in hs],dtype=np.int64))
    A=8*np.hstack(Q)-np.array([len(h[0]) for h in hs])[:,None]*w
    g=np.gcd.reduce(abs(A),axis=1)
    A=A//np.maximum(g,1)[:,None]
    return np.unique(np.vstack((np.eye(9,dtype=np.int64),A)),axis=0)
'''
(work/"ktt.py").write_text(module)
sys.path.insert(0,str(work))
import ktt as k
from collections import Counter
from scipy.optimize import linprog
import numpy as np

print("work", work, flush=True)
print("optional exact tools",
      {x: shutil.which(x) for x in ("normaliz","Normaliz","4ti2-zsolve","zsolve","cddexec","z3")},
      {x: bool(importlib.util.find_spec(x)) for x in ("PyNormaliz","cdd","z3","ppl","cypari2","lrcalc")})
print("orders",k.orders,"representatives",len(k.types),k.types)
print("signed Horn triples by rank",sorted(Counter(len(i) for i,j,h in k.horns()).items()))
assert k.lr((4,2),(4,2),(6,4,2))==3
for s in k.types:
    A=k.normals(s)
    f=linprog(np.ones(9),A_ub=-A,b_ub=-np.ones(len(A)),bounds=(0,None),method="highs")
    print("".join(map(str,s)),len(A),
          "zero row" if np.any(~A.any(axis=1)) else "no zero row",
          "strict LP feasible" if f.success else f.message,flush=True)
```
