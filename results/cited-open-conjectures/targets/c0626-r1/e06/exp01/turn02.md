```python
from itertools import product
from collections import Counter
import numpy as np

pts = [(i % 3, i // 3) for i in range(9)]
perms = [tuple((a+x*u+y*s)%3 + 3*((b+x*v+y*t)%3) for x,y in pts)
         for a,b in pts for u,v in pts for s,t in pts if (u*t-v*s)%3]
anchors = {(i,j): [p for p in perms if p[:2] == (i,j)]
           for i in range(9) for j in range(9) if i != j}

def hist(pre=(), left=23):
    i = len(pre)
    if i == 9:
        if left or sum(x > 0 for x in pre) > 7:
            return
        for a in range(9):
            for b in range(9):
                if a != b and (pre[a],pre[b]) == pre[:2]:
                    if any(tuple(pre[k] for k in p) > pre for p in anchors[a,b]):
                        return
        yield pre
        return
    cap = 8 if not i else pre[0] if i == 1 else pre[1] if i <= 3 else pre[3]
    for v in range(min(left,cap),-1,-1):
        if left-v <= (8-i)*(v if i in (0,1,3) else cap):
            yield from hist(pre+(v,),left-v)

H = np.array(list(hist()), dtype=np.int16)
keep = []
for start in range(0,len(H),512):
    h = H[start:start+512]
    d = np.zeros((len(h),9,9),dtype=np.int16)
    d[:,0,0] = 1
    for j,(a,b) in enumerate(pts):
        for k in range(1,9):
            mask = h[:,j] >= k
            if not mask.any(): break
            v = d[mask]
            w = v.copy()
            w[:,1:,:] += a*v[:,:-1,:]
            w[:,:,1:] += b*v[:,:,:-1]
            d[mask] = w%3
    keep.extend(h[(d[:,7,8]==0)&(d[:,8,7]==0)&(d[:,8,8]==2)].tolist())
assert len(keep) == 178

# Constant full pair sum at each occupied site. Fix the lifts of three
# affinely independent sites by an affine map over Z/9 reducing to identity.
lifts = {}
for d in range(2,5):
    q = np.array(list(product(range(9),repeat=d)), dtype=np.int16)
    lifts[d] = q%3, q//3
classes = Counter()
tried = Counter()
survive = Counter()
examples = {}
for h in keep:
    ids = [i for i in range(9) if h[i]]
    s = len(ids)
    i,j = ids[:2]
    ax,ay = pts[i]
    dx,dy = pts[j][0]-ax,pts[j][1]-ay
    k = next(k for k in ids[2:] if (dx*(pts[k][1]-ay)-dy*(pts[k][0]-ax))%3)
    ids = [i,j,k]+[t for t in ids if t not in (i,j,k)]
    base = np.array([pts[i] for i in ids], dtype=np.int16)
    counts = [h[i] for i in ids]
    A,B = lifts[s-3]
    live = np.arange(len(A))
    tried[s] += len(live)
    # A forbidden indexed subset exists iff its multiplicity vector is
    # within the capacities and both spatial coordinates vanish mod 9.
    for prefix in product(*(range(v+1) for v in counts[:-1])):
        n = sum(prefix)
        for target in (9,18):
            tail = target-n
            if not (0 <= tail <= counts[-1]): continue
            c = np.array(prefix+(tail,),dtype=np.int16)
            x,y = c@base
            if x%3 or y%3: continue
            okx = (A[live]@c[3:]+x//3)%3
            oky = (B[live]@c[3:]+y//3)%3
            live = live[(okx!=0)|(oky!=0)]
            if not len(live): break
        if not len(live): break
    if len(live):
        classes[s] += 1
        survive[s] += len(live)
        ex = examples.setdefault(s,[])
        if len(ex) < 3:
            a = int(live[0])
            z = base.copy()
            z[3:,0] += 3*A[a]
            z[3:,1] += 3*B[a]
            ex.append(list(zip(counts,z.tolist())))
print("support : (histograms, normalized full lifts, surviving histograms, surviving lifts)")
for s in (5,6,7):
    print(s, (sum(sum(x>0 for x in h)==s for h in keep),tried[s],classes[s],survive[s]))
print("pair-core survivors, as (multiplicity,[x,y]) in C9^2:",examples)
```
