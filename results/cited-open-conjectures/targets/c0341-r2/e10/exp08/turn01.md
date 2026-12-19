```python
import itertools as it
import numpy as np
from collections import Counter

K = [s for s in range(128) if s.bit_count() == 3]
def bits(*ii):
    return sum(1 << i for i in ii)

# Each of these corner templates extends consistently to the whole cube.
# For the two four-label templates, identify antipodal cube corners.
templates = {
    "coordinate": [bits(0,2,4), bits(1,2,4), bits(1,3,4), bits(0,3,4)],
    "omit_one": [15 ^ (1 << i) for i in range(4)],
    "common_two": [bits(4,5,i) for i in range(4)],
    "checker": [bits(0,1,2), bits(0,1,3)] * 2,
    "constant": [7] * 4,
}
def shortest(A,B,par):
    j = 3 - (A&B).bit_count()
    return 7-2*j if par else 2*j
def mins(valid):
    keep = valid.copy()
    for i in range(valid.ndim):
        hi = [slice(None)]*valid.ndim
        lo = hi.copy()
        hi[i],lo[i] = slice(2,None),slice(None,-2)
        keep[tuple(hi)] &= ~valid[tuple(lo)]
    return np.argwhere(keep)+1

# Exact odd-cycle filter on the unsubdivided two-center skeleton.
rim = [(0,1),(1,2),(2,3),(3,0)]
sp = [(4,0),(4,1),(4,2),(5,0),(5,2),(5,3),(4,5)]
edges = rim+sp
adj = [[] for _ in range(6)]
for i,(a,b) in enumerate(edges):
    adj[a].append((b,i)); adj[b].append((a,i))
cycles = set()
def walk(a,v,seen,path):
    for w,e in adj[v]:
        if w==a and len(path)>=2:
            cycles.add(tuple(sorted(path+[e])))
        elif w>a and w not in seen:
            walk(a,w,seen|{w},path+[e])
for a in range(6): walk(a,a,{a},[])
grid = np.indices((5,)*7,dtype=np.int16)+1
valid = np.ones((5,)*7,dtype=bool)
for C in cycles:
    length = sum(2 if e<4 else grid[e-4] for e in C)
    valid &= ((length%2==0)|(length>=9))
two = mins(valid)
print("two-center: cycles, valid, parity-minimal, valid xy=1, minimal xy=1:",
      len(cycles),int(valid.sum()),len(two),int(valid[...,0].sum()),int(sum(two[:,-1]==1)))

# Every non-rim cycle of a hub uses two spokes and one rim arc.
# The two arcs have the same parity, so only their minimum is needed.
hg = np.indices((5,)*8,dtype=np.int16)+1
hv = np.ones((5,)*8,dtype=bool)
for i,j in it.combinations(range(8),2):
    length = hg[i]+hg[j]+min(j-i,8+i-j)
    hv &= ((length%2==0)|(length>=9))
hub = mins(hv)
print("hub: valid, parity-minimal:",int(hv.sum()),len(hub))

def check(rows, endpoint_pairs):
    # A bit of each lookup word is one joint assignment to all disk centers.
    tab = [[sum(1<<p for p,(u,v) in enumerate(pairs)
                if shortest(u,v,l%2)<=l) for l in range(1,6)]
           for pairs in endpoint_pairs]
    ans = []
    for row in rows:
        mask = tab[0][row[0]-1]
        for i in range(1,len(row)):
            mask &= tab[i][row[i]-1]
            if not mask: break
        ans.append(bool(mask))
    return np.array(ans)
two_ok, hub_ok = [], []
for name,F in templates.items():
    pairs = list(it.product(K,repeat=2))
    t = check(two, [[(F[v],p[u-4]) for p in pairs] for u,v in sp[:-1]]+[pairs])
    # At distinct neighboring corner sets in these templates the midpoint
    # is forced. For constant endpoints use the same midpoint on every edge.
    R = []
    for a,b in zip(F,F[1:]+F[:1]):
        R += [a,next(s for s in K if not(s&(a|b)))]
    h = check(hub,[[(a,s) for s in K] for a in R])
    two_ok.append(t); hub_ok.append(h)
    print(name, "failures (two xy=1, two all, hub):",
          int(sum(~t & (two[:,-1]==1))), int(sum(~t)), int(sum(~h)),
          "example failures:",
          next((tuple(map(int,r)) for r in two[~t] if r[-1]==1),None),
          next((tuple(map(int,r)) for r in hub[~h]),None))
for name,rows,ok in [("two",two,two_ok),("hub",hub,hub_ok)]:
    codes = sum(a.astype(int)<<i for i,a in enumerate(ok))
    print(name,"template acceptance histogram (bit order as above):",
          sorted(Counter(map(int,codes)).items()))
    print(name,"first uncovered:",rows[codes==0][:4].tolist())
```

