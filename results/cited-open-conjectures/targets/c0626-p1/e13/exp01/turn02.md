```python
from itertools import product
from collections import Counter
from math import comb
from hashlib import sha256
import numpy as np

odd_reps = [
    (0,1), (0,1,2,3), (0,1,3,9), (0,1,2,3,4,9),
    (0,1,2,3,6,9), (0,1,2,3,4,5,6,9),
    (0,1,2,3,4,5,6,7,8,9), (0,1,2,3,4,5,9,10),
    (0,1,3,7,9,10), (0,1,3,4,6,9,10,11),
    (0,1,2,3,4,9,10,12), (0,1,2,3,6,9,10,12),
    (0,1,3,9,12,14), (0,1,3,9,13,17)
]
p = np.array([1,3,9], dtype=np.int16)
v = np.arange(27, dtype=np.int16)[:,None] // p % 3
add = ((v[:,None]+v[None,:])%3) @ p
sub = ((v[:,None]-v[None,:])%3) @ p
mat = v[np.array(list(product(range(1,27), repeat=3)))]
lin = ((v[None,:,:] @ mat)%3) @ p
lin = lin[np.all(np.sort(lin,axis=1)==np.arange(27),axis=1)]
aff = np.concatenate([add[t,lin].astype(np.uint8) for t in range(27)])
assert len(aff)==303264
planes = np.array([(v @ a)%3==t for a in v[1:]
                   if a[np.flatnonzero(a)[0]]==1 for t in range(3)],
                  dtype=np.int16)
assert len(planes)==39

def dp(pts):
    h = len(pts)//2
    d = np.zeros((h+1,27), dtype=np.int32)
    d[0,0]=1
    for x in pts:
        d[1:] += d[:-1][:,sub[:,x]]
    target = int(((2*v[list(pts)].sum(axis=0))%3) @ p)
    assert d[h].sum()==comb(len(pts),h)
    return d,target

rows = []
by_odd = Counter()
by_outside = Counter()
labeled = Counter()
by_rank = Counter()
for oi,odd in enumerate(odd_reps):
    a = aff[np.all(np.sort(aff[:,odd],axis=1)==odd,axis=1)]
    frontier = {()}
    for depth in range((14-len(odd))//2):
        new = set()
        powers = np.left_shift(np.uint64(1),5*np.arange(depth+1,dtype=np.uint64)[::-1])
        for pairs in frontier:
            pts = odd+pairs+pairs
            d,t = dp(pts)
            assert d[-1,t]==0
            # A split after adding x,x cannot take exactly one x.
            # Taking both requires h-1 old terms summing to t-x.
            for x in np.flatnonzero(d[-2,sub[t]]==0):
                tup = pairs+(int(x),)
                images = np.sort(a[:,tup],axis=1)
                scores = images @ powers
                new.add(tuple(map(int, images[int(scores.argmin())])))
        frontier = new
    for pairs in sorted(frontier):
        pts = odd+pairs+pairs
        d,t = dp(pts)
        assert len(pts)==14 and d[7,t]==0
        m = np.bincount(pts,minlength=27)
        stab = int(np.sum(np.all(m[a]==m,axis=1)))
        assert stab and len(aff)%stab==0
        w = len(aff)//stab
        outside = 14-int(np.max(planes @ m))
        support = np.flatnonzero(m)
        contains = [mask for mask in planes if np.all(mask[support])]
        r = 3 if not contains else 2 if len(contains)==1 else 1
        by_rank[r]+=1
        by_odd[len(odd)]+=1
        by_outside[outside]+=1
        labeled[outside]+=w
        rows.append((oi,pairs,w,outside))
    print("odd representative",odd,"=>",len(frontier),"failure orbits",flush=True)

# Portable format: odd_reps[oi] contributes one copy of each entry;
# each entry of pairs contributes two more copies.
encoded = ''.join(f"{oi}:{','.join(map(str,pairs))}:{w}:{o}\n"
                  for oi,pairs,w,o in rows).encode('ascii')
print("14-term failure orbits:",len(rows),"labeled histograms:",sum(labeled.values()))
print("orbits by odd count:",sorted(by_odd.items()))
print("orbits by affine dimension:",sorted(by_rank.items()))
print("minimum terms outside any plane -> (orbits,labeled histograms):",
      [(j,by_outside[j],labeled[j]) for j in sorted(by_outside)])
print("table SHA256:",sha256(encoded).hexdigest())
print("max-outside examples:",[(odd_reps[i],b) for i,b,_,o in rows
                              if o==max(by_outside)][:16])
```
