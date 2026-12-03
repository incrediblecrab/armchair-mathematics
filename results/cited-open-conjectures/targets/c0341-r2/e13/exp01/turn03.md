```python
from itertools import product, combinations
from collections import Counter
import numpy as np

# Direct k=3 check, independent of cut extraction: test actual (7:3)
# endpoint sets for every pair of compatible augmented half-bipyramids.
def direct_k3():
    k, N, m = 3, 9, 5
    R = range(m)
    K = [s for s in range(128) if s.bit_count() == k]
    delta = {s: {t: k-(s&t).bit_count() for t in K} for s in K}

    # Stabilizer orbits when appending one more endpoint set: its counts in
    # the current incidence cells completely characterize the extension.
    states = [((), (127,))]
    for _ in range(4):
        nxt = []
        for t, cells in states:
            seen = set()
            for s in K:
                key = tuple((s & c).bit_count() for c in cells)
                if key in seen:
                    continue
                seen.add(key)
                split = tuple(a for c in cells for a in (c&s, c&~s) if a)
                nxt.append((t+(s,), split))
        states = nxt
    reps = [t for t,_ in states]
    print("k=3 ordered separator orbits", len(reps), flush=True)

    # Separator p,q,a,b; internal vertices x,y on the rim arc a-x-y-b.
    # Column order: px,qx,ax,py,qy,by,xy.
    shape = (m,)*7
    cols = np.zeros((m**7, (len(reps)+63)//64), dtype=np.uint64)
    boundary = [0]*m**4
    slices = [slice(j,j+2) for j in range(k+1)]
    for bit,(p,q,a,b) in enumerate(reps):
        outer = (delta[p][a],delta[q][a],delta[p][b],delta[q][b])
        for pa,qa,pb,qb in product(*[(j,j+1) for j in outer]):
            boundary[((pa*m+qa)*m+pb)*m+qb] |= 1<<bit
        hit = np.zeros(shape, dtype=bool)
        xs = [(slices[delta[p][x]],slices[delta[q][x]],slices[delta[a][x]]) for x in K]
        ys = [(slices[delta[p][y]],slices[delta[q][y]],slices[delta[b][y]]) for y in K]
        for x,ix in zip(K,xs):
            for y,iy in zip(K,ys):
                hit[ix+iy+(slices[delta[x][y]],)] = True
        cols[hit.ravel(),bit//64] |= np.uint64(1<<(bit%64))
    unique,ids = np.unique(cols, axis=0, return_inverse=True)
    ids = ids.ravel()
    masks = [sum(int(v)<<(64*i) for i,v in enumerate(row)) for row in unique]

    # Integer test of all odd choices on a chordless triangle or quadrangle.
    def admiss(t):
        return all(sum(N-2*d if F>>i&1 else 2*d for i,d in enumerate(t)) >= N
                   for F in range(1<<len(t)) if F.bit_count()%2)
    tri,quad = [np.array([admiss(t) for t in product(R,repeat=r)]).reshape((m,)*r)
                for r in (3,4)]
    px,qx,ax,py,qy,by,xy = np.indices(shape,dtype=np.int8).reshape((7,-1))
    middle = tri[px,py,xy] & tri[qx,qy,xy]
    U = [middle & tri[px,qx,z] & tri[py,qy,z] for z in R]
    V = [quad[ax,xy,by,h] for h in R]

    counts = Counter()
    smallest = len(reps)+1
    for bi,(pa,qa,pb,qb) in enumerate(product(R,repeat=4)):
        outside = tri[pa,px,ax] & tri[qa,qx,ax] & tri[pb,py,by] & tri[qb,qy,by]
        for z,h in product(R,repeat=2):
            if not (tri[pa,qa,z] and tri[pb,qb,z] and tri[pa,pb,h] and tri[qa,qb,h]):
                continue
            good = outside & U[z] & V[h]
            n = int(good.sum())
            if not n:
                continue
            counts["augmented seams"] += 1
            counts["ordered halves"] += n
            counts["ordered completed labelings"] += n*n
            pal = {boundary[bi] & masks[i] for i in np.unique(ids[good])}
            minima = []
            for v in sorted(pal,key=int.bit_count):
                if not any((w&v)==w for w in minima):
                    minima.append(v)
            counts["distinct palettes summed over seams"] += len(pal)
            counts["minimal palettes summed over seams"] += len(minima)
            for i,v in enumerate(minima):
                for w in minima[:i+1]:
                    counts["minimal pairs"] += 1
                    size = (v&w).bit_count()
                    if size == 0:
                        def labels(target):
                            t = next(t for t in np.flatnonzero(good)
                                     if (boundary[bi]&masks[ids[t]])==target)
                            return tuple(map(int,np.unravel_index(t,shape)))
                        print("integral coloring obstruction, NOT a fractional hit:",
                              (pa,qa,pb,qb,z,h), labels(v), labels(w), flush=True)
                        return
                    smallest = min(smallest,size)
    print("exact k=3 gluing:",dict(counts),"minimum intersection",smallest,flush=True)

direct_k3()

# For both color scales, verify the path-extension step from disjointness
# alone. Fix one endpoint B, and track j=|A\B|. A neighbor of A chooses
# b-h colors from B\A and h from the complement of A union B.
for scale in (1,2):
    tested = accepted = 0
    for k in (3,2,*range(4,18)):
        N = 2*k+3
        b, a = scale*k, scale*(2*k+1)
        reach = [{0}]
        for _ in range(N):
            reach.append({h for j in reach[-1]
                          for h in range(b+1) if b-h<=j and h<=a-b-j})
        for d in range(k+2):
            actual = reach[2*d] & reach[N-2*d]
            expected = {j for j in range(b+1) if scale*(d-1)<=j<=scale*d}
            assert actual == expected, (scale,k,d,actual,expected)
            tested += b+1
            accepted += len(actual)
    print("path scale",scale,"exact (k,d,j) cases",tested,"extendable",accepted)
```
