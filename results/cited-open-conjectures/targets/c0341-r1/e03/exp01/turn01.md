```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
import numpy as np

# At k=2, lengths >=4 are interchangeable for this test: both parities
# allow every pair of 2-sets, and no such edge lies on a cycle of length 3 or 5.
B = [(0,1), (0,2), (1,2)]
E = B + [(u,v) for u in range(3) for v in range(3,6) if v != u+3] + list(combinations(range(3,6),2))
ei = {e:i for i,e in enumerate(E)}
colors = [sum(1 << x for x in s) for s in combinations(range(5),2)]
def pattern(t):
    return tuple(sorted(sum(((s >> c) & 1) << j for j,s in enumerate(t)) for c in range(5)))
rep = {}
for t in product(colors,repeat=3):
    rep.setdefault(pattern(t),t)
R = list(rep.values())
assert len(R) <= 57

# Each bit is an exact eight-mass LP witness on the boundary: its five
# equally likely colors have the indicated three-corner membership patterns.
base = np.zeros(3**9,dtype=np.uint64)
for j,t in enumerate(R):
    inds = []
    for z in product(colors,repeat=3):
        a = t+z
        idx = 0
        for u,v in E[3:]:
            idx = 3*idx + (a[u]&a[v]).bit_count()
        inds.append(idx)
    base[np.unique(inds)] |= np.uint64(1 << j)
tab = base.reshape((3,)*9)
for i in range(9):
    a,b,c = (tab.take(h,axis=i) for h in range(3))
    # Intersection size 0, >=1, <=1, or arbitrary for lengths 1,2,3,>=4.
    tab = np.stack((a,b|c,a|b,a|b|c),axis=i)
tab = tab.ravel()
D = np.indices((4,)*9,dtype=np.uint8).reshape(9,-1)+1
N = tab.size
def indexed(path):
    edges = [tuple(sorted(e)) for e in zip(path,path[1:])]
    return tuple(ei[e] for e in edges) if all(e in ei for e in edges) else None
cycles = []
for r in (3,4,5):
    for p in permutations(range(6),r):
        if p[0] == min(p) and p[1] < p[-1]:
            ix = indexed(p+(p[0],))
            if ix is not None:
                cycles.append(ix)
paths = []
for u,v in B:
    mid = [j for j in range(6) if j not in (u,v)]
    paths.append([ix for r in range(3) for p in permutations(mid,r)
                  if (ix := indexed((u,)+p+(v,))) is not None])

print("edges",E,"boundary orbits",len(R),"short core cycles",len(cycles),flush=True)
tot = Counter()
examples = []
for bd in combinations_with_replacement(range(1,5),3):
    L = list(bd)+list(D)
    good = np.ones(N,dtype=bool)
    for es in cycles:
        d = sum(L[e] for e in es)
        good &= ~np.asarray(((d == 3) | (d == 5)),dtype=bool)
    allowed = 0
    for j,t in enumerate(R):
        if all((t[u]&t[v]).bit_count() in ((0,), (1,2), (0,1), (0,1,2))[h-1]
               for (u,v),h in zip(B,bd)):
            allowed |= 1 << j
    m = tab & np.uint64(allowed)
    # A new short odd cycle must split at two of the three seam corners.
    # A 1-edge side is shared, so the sole possible new obstruction is 2+3.
    sig = np.zeros(N,dtype=np.uint8)
    for j,pp in enumerate(paths):
        for h,bit in ((2,j),(3,3+j)):
            flag = np.zeros(N,dtype=bool)
            for es in pp:
                flag |= (sum(L[e] for e in es) == h)
            sig |= flag.astype(np.uint8) << bit
    ids = np.flatnonzero(good)
    packed = (m[ids] << np.uint64(6)) | sig[ids].astype(np.uint64)
    keys,first,counts = np.unique(packed,return_index=True,return_counts=True)
    masks = keys >> np.uint64(6)
    p2,p3 = keys & np.uint64(7),(keys >> np.uint64(3)) & np.uint64(7)
    viable = clash = filtered_clash = 0
    for i,(mask,n) in enumerate(zip(masks,counts)):
        ok = (((p2[i]&p3) | (p3[i]&p2)) == 0)
        disj = ((masks & mask) == 0)
        viable += int(n)*int(counts[ok].sum())
        clash += int(n)*int(counts[ok & disj].sum())
        filtered_clash += int(n)*int(counts[~ok & disj].sum())
        jj = np.flatnonzero(ok & disj)
        if jj.size and len(examples) < 12:
            j = int(jj[0])
            examples.append((bd,tuple(map(int,D[:,ids[first[i]]])),tuple(map(int,D[:,ids[first[j]]]))))
    zero = int(counts[masks==0].sum())
    tot.update(caps=len(ids), single_unresolved=zero, ordered_pairs=len(ids)**2,
               eligible_pairs=viable, eligible_unresolved=clash, short_cycle_disjoint=filtered_clash)
    print(bd,"caps",len(ids),"single unresolved",zero,"profiles",len(keys),
          "eligible ordered gluings",viable,"no common five-color witness",clash,flush=True)
print("TOTAL",dict(tot),"unresolved representatives",examples)
```
