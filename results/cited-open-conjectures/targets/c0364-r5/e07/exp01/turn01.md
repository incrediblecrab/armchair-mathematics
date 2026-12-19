```python
from pathlib import Path
from tempfile import mkdtemp
import importlib.util, shutil, sys

work = Path(mkdtemp(prefix="ktt_s8_", dir=".")).resolve()
src = r'''
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import numpy as np

N = 8
def part(mask):
    return tuple((mask >> j).bit_count() for j in range(8))

def blocks(mask):
    cuts = [0] + [j+1 for j in range(7) if mask >> j & 1] + [8]
    return tuple(v-u for u,v in zip(cuts,cuts[1:]))

def rev(x):
    return int(f"{x:07b}"[::-1], 2)

def canon(p):
    return min(tuple(sorted(p)), tuple(sorted(map(rev,p))))

def orbit(p):
    from itertools import permutations
    return set(permutations(p)) | set(permutations(map(rev,p)))

def lr(a,b,c,cap=None):
    """Enumerate LR tableaux, returning left-to-right rows of the skew shape."""
    if sum(a)+sum(b)!=sum(c):
        return []
    n=len(c)
    if any(a[n:]) or any(b[n:]):
        return []
    a=(tuple(a)+(0,)*n)[:n]
    b=tuple(b)
    if any(x>y for x,y in zip(a,c)):
        return []
    cells=[(i,j) for i in range(n) for j in range(c[i]-1,a[i]-1,-1)]
    grid=[[0]*z for z in c]
    used=[0]*len(b)
    out=[]
    def visit(k):
        if k==len(cells):
            out.append(tuple(tuple(row[l:]) for row,l in zip(grid,a)))
            return
        i,j=cells[k]
        lo=grid[i-1][j]+1 if i and j<c[i-1] else 1
        hi=grid[i][j+1] if j+1<c[i] else len(b)
        for v in range(lo,min(hi,i+1)+1):
            t=v-1
            if used[t]>=b[t] or (t and used[t]>=used[t-1]):
                continue
            grid[i][j]=v
            used[t]+=1
            visit(k+1)
            used[t]-=1
            if cap is not None and len(out)>=cap:
                return
    visit(0)
    return out

@lru_cache(None)
def horns():
    rows=[]; ids=[]
    for r in range(1,8):
        subs=list(combinations(range(1,9),r))
        P={i:tuple(x-j for j,x in reversed(list(enumerate(i,1)))) for i in subs}
        sizes={i:sum(P[i]) for i in subs}
        coeff={i:tuple(8*sum(k<=j for k in i)-r*j for j in range(1,8)) for i in subs}
        bysize={}
        for k in subs:
            bysize.setdefault(sizes[k],[]).append(k)
        for ix,i in enumerate(subs):
            for j in subs[ix:]:
                for k in bysize.get(sizes[i]+sizes[j],()):
                    if len(lr(P[i],P[j],P[k],2))!=1:
                        continue
                    l=tuple(9-x for x in k[::-1])
                    for u,v in ([(i,j)] if i==j else [(i,j),(j,i)]):
                        rows.append(coeff[u]+coeff[v]+coeff[l])
                        ids.append((u,v,l))
    H=np.array(rows,dtype=np.int16)
    assert len(H)==8499, Counter(len(i) for i,j,k in ids)
    return H,ids

@lru_cache(None)
def patterns():
    cost=[sum(z*(z-1)//2 for z in blocks(m)) for m in range(128)]
    return [p for p in combinations_with_replacement(range(128),3)
            if sum(cost[m] for m in p)==13 and p==canon(p)]

def triple(weights):
    a,b,c=weights
    total=sum(map(sum,weights))
    if total%8: return None
    d=total//8
    nu=tuple(d-x for x in c[::-1])
    if nu[-1]<0: return None
    return a,b,nu

def gapvec(p):
    return np.array([m>>j & 1 for m in p for j in range(7)],dtype=np.int16)
'''
(work/"s8.py").write_text(src)
sys.path.insert(0,str(work))
from s8 import *

H,ids=horns()
np.save(work/"H.npy",H)
pats=patterns()
print("work",work.name)
print("optional binaries", {p:shutil.which(p) for p in ["normaliz","4ti2-zsolve","zsolve","z3","sage"]})
print("optional modules",{p:bool(importlib.util.find_spec(p)) for p in ["PyNormaliz","cdd","islpy","z3","lrcalc","ppl","pysat"]})
print("Horn rows by subset size", sorted(Counter(len(i) for i,j,k in ids).items()))
print("regenerated s=8 orbits",len(pats),"ordered patterns",sum(len(orbit(p)) for p in pats))
print("orbit histogram by number of positive gaps",sorted(Counter(sum(m.bit_count() for m in p) for p in pats).items()))

# A strict boundary with every designated gap exactly one is necessarily
# degree-one indecomposable: no nonzero residual can decrease any gap.
# In symmetric coordinates the trace congruence fixes the determinant shift.
D=np.array([[(m>>j)&1 for j in range(7)] for m in range(128)],dtype=np.int16)
Z=D@H[:,:7].T
Y=D@H[:,7:14].T
X=D@H[:,14:].T
strict=[]
for p in pats:
    tr=triple(tuple(part(m) for m in p))
    if tr is not None and (Z[p[0]]+Y[p[1]]+X[p[2]]).min()>0:
        strict.append(p)
print("degree-one elements at all-unit gaps:",len(strict),"orbits;",sum(len(orbit(p)) for p in strict),"ordered")
if strict:
    hist=Counter()
    for p in strict:
        tr=triple(tuple(part(m) for m in p))
        hist[len(lr(*tr,cap=4))]+=1
    print("LR counts at these elements (4 means >=4):",sorted(hist.items()))
    p=strict[0]
    tr=triple(tuple(part(m) for m in p))
    print("sample masks in invariant order",p,"triple",tr,"minimum Horn slack",int((H@gapvec(p)).min())//8)
    print("sample four witnesses",lr(*tr,cap=4))
```
