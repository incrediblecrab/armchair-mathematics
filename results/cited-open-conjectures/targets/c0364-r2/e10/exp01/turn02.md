```python
from pathlib import Path
src = r'''
import numpy as np
from itertools import combinations_with_replacement
from functools import lru_cache
import ktt8_four_hive_geometry_v1 as g

inside = np.array([i for i in range(45) if i not in g.bd],dtype=int)
D = g.R[:,inside]
ei = {frozenset(e):k for k,e in enumerate(g.edges)}
spokes = []
for k in inside:
    i,j = g.pts[k]
    spokes.append([1<<ei[frozenset((k,g.ix[i+a,j+b]))] for a,b in g.dirs])
# Every nonnegative balanced system of six edge lengths is a sum
# of opposite pairs and alternating triples (the positive circuits).
circuits=[(0,3),(1,4),(2,5),(0,2,4),(1,3,5)]
local=[]
for sp in spokes:
    masks=[sum(sp[i] for i in c) for c in circuits]
    local.append((sum(sp),masks))
wall=[]
for side in range(3):
    w=[]
    for j in range(1,8):
        k=g.ix[g.rot((j,0),side)]
        w.append(sum(1<<l for l,e in enumerate(g.edges) if k in e))
    assert all(v.bit_count()==2 for v in w)
    wall.append(w)
allmask=(1<<84)-1
initial=[[sum(w for j,w in enumerate(wall[s]) if not m>>j&1) for m in range(128)] for s in range(3)]
@lru_cache(None)
def close(p):
    u=allmask^(initial[0][p[0]]|initial[1][p[1]]|initial[2][p[2]])
    while True:
        orig=u
        for star,cs in local:
            v=u&star
            if v==star or not v: continue
            t=0
            for c in cs:
                if c&v==c: t|=c
            u^=v^t
        if orig==u: break
    if any(not (u&w) for s,m in enumerate(p) for j,w in enumerate(wall[s]) if m>>j&1):
        return -1
    return u

@lru_cache(maxsize=16384)
def basis(u):
    # Each unit pivot substitutes one variable as an integral linear
    # combination of the others, preserving the WHOLE displacement lattice.
    # Check every equation, including at the end if no unit pivot remains.
    E=D[[i for i in range(84) if not(u>>i&1)]].astype(np.int64)
    B=np.eye(21,dtype=np.int64)
    while E.size and np.any(E):
        row,col=np.where(abs(E)==1)
        if not len(row): return None
        i,j=int(row[0]),int(col[0])
        r=E[i]*E[i,j]
        keep=np.arange(E.shape[1])!=j
        B=B[:,keep]-B[:,j,None]*r[None,keep]
        E=E[:,keep]-E[:,j,None]*r[None,keep]
        assert max(abs(E).max(initial=0),abs(B).max(initial=0))<10000
    A=D@B
    assert all(not np.any(A[i]) for i in range(84) if not(u>>i&1))
    return A,B

def patterns(d):
    for p in combinations_with_replacement(range(128),3):
        if 21-sum(g.cost[m] for m in p)==d and p<=tuple(sorted(g.rev[m] for m in p)):
            yield p

def system(p):
    for q in g.orient(p):
        u=close(q)
        if u<0: continue
        ab=basis(u)
        if ab is not None: yield q,u,ab[0],ab[1]
'''
path=Path("ktt8_four_hive_support_v1.py")
if not path.exists():
    with path.open("x") as f: f.write(src)
assert path.read_text()==src
import ktt8_four_hive_support_v1 as h
import numpy as np
from collections import Counter
import time

for d in (4,2):
    start=time.monotonic()
    stats=Counter()
    sample={}
    for p in h.patterns(d):
        stats["selected"]+=1
        if any(h.close(q)<0 for q in h.g.orient(p)):
            stats["positive gap forced zero in some orientation"]+=1
            continue
        choices=list(h.system(p))
        if not choices: stats["no unit basis"]+=1; continue
        key=min(A.shape[1] for q,u,A,B in choices)
        stats["upper dim "+str(key)]+=1
        if key!=d: continue
        best=max(h.g.thin_test(h.g.normals(A)) for q,u,A,B in choices if A.shape[1]==d)
        stats["thin score "+str(best)]+=1
        sample.setdefault(best,(p,[(q,u.bit_count(),A.shape[1]) for q,u,A,B in choices]))
    print("stratum",d,sorted(stats.items()),"examples",sample,"seconds",round(time.monotonic()-start,1),flush=True)
```
