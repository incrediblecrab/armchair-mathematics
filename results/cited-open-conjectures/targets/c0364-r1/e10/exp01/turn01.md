```python
from pathlib import Path
import tempfile, shutil, importlib.util, ctypes.util
from itertools import product
from collections import Counter

work = Path(tempfile.mkdtemp(prefix="lr8_delayed_"))
src = r'''
from itertools import combinations, groupby
from functools import lru_cache

def tableaux(a,b,c):
    """LR reading order: top to bottom, right to left within rows."""
    n=len(c)
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return
    cells=[(i,j) for i in range(n) for j in range(c[i]-1,a[i]-1,-1)]
    grid=[[0]*w for w in c]
    used=[0]*n
    def rec(t):
        if t==len(cells):
            yield tuple(tuple(row[x:]) for row,x in zip(grid,a))
            return
        i,j=cells[t]
        low=grid[i-1][j]+1 if i and j<c[i-1] else 1
        high=grid[i][j+1] if j+1<c[i] else i+1
        for v in range(low,min(high,i+1)+1):
            k=v-1
            if used[k]==b[k] or (k and used[k]==used[k-1]):
                continue
            used[k]+=1
            grid[i][j]=v
            yield from rec(t+1)
            grid[i][j]=0
            used[k]-=1
    yield from rec(0)

def proper_horn(n):
    from itertools import islice
    out=[]
    for k in range(1,n):
        subs=list(combinations(range(n),k))
        tau={s:tuple(reversed([x-i for i,x in enumerate(s)])) for s in subs}
        bysize={}
        for s in subs: bysize.setdefault(sum(tau[s]),[]).append(s)
        for i in subs:
            for j in subs:
                for l in bysize.get(sum(tau[i])+sum(tau[j]),()):
                    if sum(1 for _ in islice(tableaux(tau[i],tau[j],tau[l]),2))==1:
                        out.append((i,j,l))
    return out

def cost(mask):
    sizes=[1]
    for g in mask:
        if g: sizes.append(1)
        else: sizes[-1]+=1
    return sum(t*(t-1)//2 for t in sizes)

def flag(T):
    p=next(i for i,row in enumerate(T[2:],3) if 1 in row)
    q=next(i for i,row in enumerate(T[2:],3) if 2 in row)
    r=max(i for i,row in enumerate(T,1) if 3 in row)
    return p,q,r
'''
(work/"lr.py").write_text(src)
import sys, pickle
sys.path.insert(0,str(work))
from lr import proper_horn, cost
horn=proper_horn(8)
assert len(horn)==8499, len(horn)
with (work/"horn.pkl").open("wb") as f: pickle.dump(horn,f)
masks=list(product(range(2),repeat=7))
inputs=[x for x in masks if x[:2]==(0,0) and cost(x)<=9]
outputs=[x for x in masks if not x[0] and cost(x)<=9]
cells=Counter()
for x,y,z in product(inputs,inputs,outputs):
    if cost(x)+cost(y)+cost(z)>13: continue
    for p,q in [(4,5),(5,6)]:
        if x[p-2]:  # no skew box can be above the delayed 1
            cells[p,q,z[1]]+=1
print("workspace",work)
print("exact proper Horn counts by subset size",sorted(Counter(len(i) for i,j,k in horn).items()))
print("candidate support counts before Horn/width/flag feasibility; key=(p,q,nu2>nu3)",sorted(cells.items()))
print("executables",{s:shutil.which(s) for s in ("normaliz","Normaliz","4ti2-zsolve","zsolve","z3","cvc5","g++")})
print("modules",{s:bool(importlib.util.find_spec(s)) for s in ("PyNormaliz","z3","ppl","pyscipopt","highspy","sympy","pysat")})
print("libraries",{s:ctypes.util.find_library(s) for s in ("normaliz","z3","isl","ppl","gmp")})
```
