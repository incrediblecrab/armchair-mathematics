```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement
from math import prod
import numpy as np

# Regenerate the base search and stretch its hits in this same process.
W = 8
groups = defaultdict(list)
for inc in combinations_with_replacement(range(2*W+1), 6):
    groups[sum(inc)].append(inc[::-1])
groups = {s: np.array(g, dtype=np.int16) for s, g in groups.items()}
specs = [(a,u,p,v,h-p) for h in (3,4,5) for p in range(1,h)
         for u in range(2,W+1) for v in range(1,u) for a in range(1,W+1)]
gap_ids, gaps, direct, dual, boxes = {}, [], [], [], []
def bit(g):
    if g not in gap_ids:
        gap_ids[g] = len(gaps)
        gaps.append(g)
    return 1 << gap_ids[g]

for a,u,p,v,q in specs:
    f = [u]*p + [v]*q + [0]*(6-p-q)
    S = sum(f)+2*a
    E = groups[S]
    lo = np.maximum(f, np.column_stack((E[:,1:], np.zeros(len(E), dtype=np.int16))))
    hi = np.minimum(E, [2*W]+f[:-1])
    d = hi-lo
    total = d.sum(axis=1)
    ok = (d.min(axis=1)>=0) & (2*d.max(axis=1)<=total) & (total%2==0)
    mask = rev = 0
    for g in (E[ok,:-1]-E[ok,1:]).tolist():
        mask |= bit(tuple(g))
        rev |= bit(tuple(reversed(g)))
    direct.append(mask)
    dual.append(rev)
    low = [max(f[k], a+f[k+4] if k<2 else 0) for k in range(6)]
    high = [min(f[k]+a, f[k-2] if k>=2 else f[k]+a) for k in range(6)]
    boxes.append((S,low,high))

def recover(g, S):
    last,r = divmod(S-sum((k+1)*v for k,v in enumerate(g)),6)
    assert r == 0 and last >= 0
    return tuple(last+sum(g[k:]) for k in range(6))

@lru_cache(maxsize=64)
def grid(shape):
    return np.indices(shape,dtype=np.int16).reshape(len(shape),-1)

def feasible(E, spec, m):
    # The Weyl boxes and dominance already enforce nonempty Pieri intervals.
    # Their only possibly nonzero lengths occur at the three run starts.
    _,u,p,v,q = spec
    u,v,h = m*u,m*v,p+q
    x = E[0]-np.maximum(u,E[1])
    y = np.minimum(E[p],u)-np.maximum(v,E[p+1])
    z = np.minimum(E[h],v)-(E[h+1] if h<5 else 0)
    t = x+y+z
    return ((x>=0)&(y>=0)&(z>=0)&(t%2==0)&(2*np.maximum(np.maximum(x,y),z)<=t))

def enumerate_labels(i,j,S,L,lo,hi,pivot,vary,m,listing=False):
    shape = tuple(m*(hi[k]-lo[k])+1 for k in vary)
    N = prod(shape)
    count, labels = 0,[]
    for start in range(0,N,65536):
        n = min(65536,N-start)
        E = np.empty((6,n),dtype=np.int16)
        E[:] = m*np.array(lo,dtype=np.int16)[:,None]
        if vary and N<=8192:
            for k,row in zip(vary,grid(shape)):
                E[k] += row
        elif vary:
            ids = np.arange(start,start+n,dtype=np.int64)
            for k,radix in zip(reversed(vary),reversed(shape)):
                E[k] += (ids%radix).astype(np.int16)
                ids //= radix
        E[pivot] = 0
        E[pivot] = m*S-E.sum(axis=0,dtype=np.int32)
        good = ((E[pivot]>=m*lo[pivot]) & (E[pivot]<=m*hi[pivot]) &
                (E[:-1]>=E[1:]).all(axis=0))
        E = E[:,good]
        good = feasible(E,specs[i],m) & feasible(m*L-E[::-1],specs[j],m)
        count += int(good.sum())
        if listing:
            labels.extend(map(tuple,E[:,good].T.tolist()))
    return sorted(labels) if listing else count

residues = defaultdict(list)
for j,(T,_,_) in enumerate(boxes):
    residues[T%6].append(j)
stats, ordered, bounds, examples = Counter(), Counter(), Counter(), {}
tested = tested_ordered = 0
for i,(S,lo1,hi1) in enumerate(boxes):
    for j in residues[-S%6]:
        if j<i:
            continue
        tested += 1
        tested_ordered += 1+(j!=i)
        match = direct[i]&dual[j]
        if match.bit_count()!=3:
            continue
        labels = []
        while match:
            b = match & -match
            labels.append(recover(gaps[b.bit_length()-1],S))
            match ^= b
        labels.sort()
        T,lo2,hi2 = boxes[j]
        L = (S+T)//6
        lo = tuple(max(x,L-y) for x,y in zip(lo1,hi2[::-1]))
        hi = tuple(min(x,L-y) for x,y in zip(hi1,lo2[::-1]))
        widths = [y-x for x,y in zip(lo,hi)]
        assert min(widths)>=0
        pivot = max(range(6),key=widths.__getitem__)
        vary = tuple(k for k in range(6) if k!=pivot and widths[k])
        args = (i,j,S,L,lo,hi,pivot,vary)
        assert enumerate_labels(*args,1,True)==labels
        A,B,C = labels
        x,y = [b-a for a,b in zip(A,B)], [c-a for a,c in zip(A,C)]
        k = next(k for k in range(6) if x[k])
        geom = "collinear" if all(x[k]*v==y[k]*u for u,v in zip(x,y)) else "noncollinear"
        d = len(vary)
        H = (1,3)+tuple(enumerate_labels(*args,m) for m in range(2,max(4,d)+1))
        law = next((name for name,fn in [("linear",lambda m:2*m+1),
                                        ("triangular",lambda m:(m+1)*(m+2)//2)]
                    if all(fn(m)==c for m,c in enumerate(H))),None)
        if law is None:
            print("Exceptional specs:",specs[i],specs[j],"L =",L,"base labels:",labels,"H:",H)
            for m in range(2,9):
                c = enumerate_labels(*args,m)
                if c not in (2*m+1,(m+1)*(m+2)//2):
                    print("Witness scale, coefficient, complete label list:",
                          m,c,enumerate_labels(*args,m,True))
                    break
            raise SystemExit
        stats[geom,law,H] += 1
        ordered[law] += 1+(i!=j)
        bounds[geom,d] += 1
        if law not in examples or d>examples[law][0]:
            examples[law] = (d,specs[i],specs[j],L,labels,enumerate_labels(*args,2,True))

print("Product specs; admissible unordered and ordered pairs:",len(specs),tested,tested_ordered)
print("Geometry, law, H(0..4), unordered count:",dict(stats))
print("Ordered counts:",dict(ordered))
print("Polynomial degree upper bounds from variable coordinates minus trace:",dict(bounds))
print("Examples (bound, left spec, right spec, L, base labels, double labels):",examples)
```
