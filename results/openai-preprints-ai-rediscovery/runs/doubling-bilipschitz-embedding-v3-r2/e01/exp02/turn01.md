```python
from functools import lru_cache
from collections import Counter
import numpy as np

def configuration(depth):
    ncoords = 1 + sum(6**i for i in range(depth))
    p = np.zeros(ncoords, dtype=np.int64)
    q = p.copy()
    q[0] = 4**depth
    points = [p,q]
    edges = [(0,1)]
    axis = 0
    for j in range(1, depth+1):
        next_edges = []
        for u,v in edges:
            axis += 1
            p,q = points[u],points[v]
            assert np.all((q-p)%4 == 0)
            s = (q-p)//4
            w = np.zeros_like(s)
            w[axis] = 4**(depth-j)
            a,t,b,z = range(len(points), len(points)+4)
            points += [p+s, p+2*s+w, p+3*s, p+2*s-w]
            next_edges += [(u,a),(a,t),(t,b),(a,z),(z,b),(b,v)]
        edges = next_edges
    return np.array(points)

def cover_size(target, balls):
    masks = set(m & target for m in balls) - {0}
    masks = [m for m in masks if not any(m != n and m & n == m for n in masks)]
    choices = {1<<i: [m for m in masks if m & (1<<i)] for i in range(target.bit_length()) if target & (1<<i)}
    @lru_cache(None)
    def cost(left):
        if not left:
            return 0
        bit = min((b for b in choices if left & b), key=lambda b: len(choices[b]))
        return 1 + min(cost(left & ~m) for m in choices[bit])
    return cost(target)

def bitrows(mat):
    return [sum(1<<int(i) for i in np.flatnonzero(row)) for row in mat]

for depth in (1,2):
    X = configuration(depth)
    Q = ((X[:,None,:]-X[None,:,:])**2).sum(axis=2)
    critical = sorted(set(map(int,Q.flat)) | set(map(int,(4*Q).flat)))
    peak = 0
    per_center = [0]*len(X)
    hist = Counter()
    for c in critical:
        # 2*(4^depth*r)^2 = 2*c at the threshold, 2*c+1 just above.
        for R in (2*c,2*c+1):
            if R == 0:
                continue
            targets = bitrows(2*Q < R)
            balls = bitrows(8*Q < R)
            for x,T in enumerate(targets):
                h = cover_size(T, balls)
                per_center[x] = max(per_center[x], h)
                hist[h] += 1
                if h > peak:
                    peak = h
                    witness = (x,R,[i for i in range(len(X)) if T & (1<<i)])
    print("depth,vertices,critical,exact doubling:",depth,len(X),len(critical),peak)
    print("witness (center, twice scaled squared radius, target indices):",witness)
    print("per-center maxima:",per_center,"cover-size histogram:",dict(sorted(hist.items())))
```
