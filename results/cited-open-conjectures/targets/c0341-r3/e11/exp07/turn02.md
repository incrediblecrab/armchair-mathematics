```python
from pathlib import Path
import sys, itertools as it, collections, shutil, time
root=Path('/tmp/prism_masks_qknz__st')
sys.path.insert(0,str(root))
from core import *

# Decompose the prism into five columns. In a column the four rim terminals
# are the boundary; only the spoke is internal. Complete the boundary with
# paired paths preserving odd girth. For each completed boundary metric,
# find boundary color orbits that extend to EVERY eligible choice of spoke
# labels. Such orbits can later be glued across columns.
src=r'''
import itertools as it
import numpy as np
from core import m3,tri
from collections import Counter
edges4=list(it.combinations(range(4),2))
T=set(map(tuple,tri.tolist()))
def good(q):
    return sum(q)<=9 and 2*max(q)<=sum(q)
def orbit(A):
    return tuple(sorted(sum(((a>>j)&1)<<i for i,a in enumerate(A)) for j in range(7)))
def labels(x,y):
    r=(x&y).bit_count()
    return tuple(p for p in range(1,5) if max(0,3-p)<=r<=4-p)
def intervals(A):
    return [labels(A[i],A[j]) for i,j in it.combinations(range(len(A)),2)]
def index(t):
    return sum((p-1)<<(2*i) for i,p in enumerate(t))
def four_data():
    bykey={}
    for y in (56,25,11,7):
        assert y in m3
        for z,w in it.product(m3,repeat=2):
            A=(7,y,z,w)
            bykey.setdefault(orbit(A),A)
    instances=list(bykey.values())
    ext=[]
    for A in instances:
        bits=0
        for s in m3:
            for t in it.product(*(labels(a,s) for a in A)):
                bits|=1<<index(t)
        ext.append(bits)
    legal={}
    base={}
    univ={}
    for q in it.product(range(1,5),repeat=6):
        d=dict(zip(edges4,q))
        if not all(good([d[i,j],d[j,k],d[i,k]]) for i,j,k in it.combinations(range(4),3)):
            continue
        xs=[t for t in it.product(range(1,5),repeat=4)
            if all(good((q[h],t[i],t[j])) for h,(i,j) in enumerate(edges4))]
        legal[q]=sum(1<<index(t) for t in xs)
        base[q]=[];univ[q]=[]
    for h,A in enumerate(instances):
        for q in it.product(*intervals(A)):
            if q in legal:
                base[q].append(h)
                if not legal[q]&~ext[h]:
                    univ[q].append(h)
    return instances,ext,legal,base,univ
'''
(root/'boundary.py').write_text(src)
from boundary import *
a,ext,legal,base,univ=four_data()
print("compiler",shutil.which("g++"),"K4 orbits",len(a),"ordered metrics",len(legal),
      "K4-spoke ordered metrics",sum(x.bit_count() for x in legal.values()))
print("universal boundary orbit counts by metric",sorted(Counter(map(len,univ.values())).items()))
print("non-universal examples",[(q,len(base[q]),len(univ[q])) for q in legal if not univ[q]][:6])

# If some boundary metrics lack universal orbits, test instead exact
# fractional boundary laws: a mixture of colored four-set orbits need
# not keep the same seven unscaled colors when the spoke changes.
# Also measure how much the fixed column itself reduces the difficulty.
fixed_good=fixed_tot=0
for q in legal:
    # Ordering of boundary: top backward, bottom backward, top forward, bottom forward.
    if q[edges4.index((0,2))]!=1:continue
    for t in it.product(range(1,5),repeat=4):
        if t[0]!=4 or t[2]!=4 or not (legal[q]>>index(t))&1:continue
        fixed_tot+=1
        if any((ext[h]>>index(t))&1 for h in base[q]):fixed_good+=1
print("fixed-column completed metrics with some exact coloring",fixed_good,"/",fixed_tot)

# Compute the optimal elimination width and an order by a subset DP on the actual core.
nbr=[sum(1<<w for w in G[v]) for v in range(15)]
full=(1<<15)-1
dp=[16]*(full+1);dp[0]=0;parent={}
for s in range(full):
    for v in range(15):
        if s>>v&1:continue
        seen=0;fr=nbr[v]&s;out=nbr[v]&~s
        while fr:
            b=fr&-fr;fr-=b;seen|=b
            n=nbr[b.bit_length()-1];out|=n&~s;fr|=n&s&~seen
        ns=s|(1<<v);val=max(dp[s],(out&~(1<<v)).bit_count())
        if val<dp[ns]:dp[ns]=val;parent[ns]=v
s=full;order=[]
while s:
    v=parent[s];s^=1<<v;order.append(v)
print("exact elimination width",dp[-1],"order",order[::-1])
```
