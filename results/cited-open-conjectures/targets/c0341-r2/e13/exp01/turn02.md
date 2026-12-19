```python
from itertools import product, permutations, combinations
from collections import Counter
import numpy as np

# Reduce the exact Farkas search to small odd cut circuits.  Normalize each
# extracted cut by excluding vertex 7: it is now a vector in F_2^7.  The XOR
# of ALL N cuts is zero because every original y_e=2d_e is even and B6 is
# connected. A smallest odd zero-XOR sublist is a circuit: any proper even
# dependency could be deleted, and a proper odd dependency contradicts
# minimality. Its odd size is therefore 1,3,5,or 7. The complementary sublist
# has even size and zero XOR. Give each complementary cut two half-colors,
# one on each shore, to lift an endpoint solution on the small circuit.
#
# Size 1: the cut is constant. Discard it and any two other cuts; no edge
# loses more than two crossings. The N-3 remaining cuts in complementary
# half-colors give marginal k, total 2k (plus one empty color), and all
# differences in [d-1,d]. Size 3: the same deletion works, since each edge
# has an even number of crossings in the three deleted cuts.
#
# Test the remaining circuit sizes 5 and 7 by covering ALL admissible B6
# labelings at their corresponding k, not just labelings realized by circuits.
# Open opposite rim vertices a,b. Both sides are a length-three rim path
# a-x-y-b with poles p,q. Add metric labels on pq and ab for admissibility
# ONLY, not as endpoint-color restrictions. A missing pair can always be
# given such a label: if E,O are its shortest even/odd walk lengths, E+O>=N;
# choose integral d in [max(0,(N-O)/2), min(k+1,E/2)], ignoring infinities.
# Adding paths 2d,N-2d preserves odd girth. Add the two missing pairs in turn.
# After augmentation each side is K2 joined to C4, so the only chordless
# cycles are its triangles and the C4. The augmented separator is a clique.
def check(k):
    N, q, m = 2*k+3, 2*k+1, k+2
    R = range(m)
    K = [s for s in range(1<<q) if s.bit_count()==k]
    def j(s,t): return k-(s&t).bit_count()

    # Each coloring orbit of the ordered vertices (p,q,a,b) gets one bit.
    # The histogram of the incidence pattern of each color is a complete
    # invariant under permutation of colors.
    def key(t):
        return tuple(sorted(sum(((s>>c)&1)<<i for i,s in enumerate(t))
                            for c in range(q)))
    reps = {}
    for t in product(K,repeat=4):
        reps.setdefault(key(t), t)
    reps = list(reps.values())
    shape = (m,)*7
    # Internal label order: px, qx, ax, py, qy, by, xy.
    colors = np.zeros((m**7,(len(reps)+63)//64),dtype=np.uint64)
    boundary = [0]*m**4
    for bit,(p,qv,a,b) in enumerate(reps):
        ds = [j(p,a),j(qv,a),j(p,b),j(qv,b)]
        for t in product(*[(i,i+1) for i in ds]):
            bi = ((t[0]*m+t[1])*m+t[2])*m+t[3]
            boundary[bi] |= 1<<bit
        found = np.zeros(shape,dtype=bool)
        for x,y in product(K,repeat=2):
            ds = [j(p,x),j(qv,x),j(a,x),j(p,y),j(qv,y),j(b,y),j(x,y)]
            found[tuple(slice(i,i+2) for i in ds)] = True
        colors[found.ravel(),bit//64] |= np.uint64(1<<(bit%64))
    unique,ids = np.unique(colors,axis=0,return_inverse=True)
    ids = ids.ravel()
    mask = [sum(int(v)<<(64*i) for i,v in enumerate(row)) for row in unique]

    tri = np.array([2*max(s)<=sum(s)<=N for s in product(R,repeat=3)]).reshape((m,)*3)
    quad = np.ones((m,)*4,dtype=bool)
    for ds in product(R,repeat=4):
        for f in (1,3):
            for F in combinations(range(4),f):
                if sum(N-2*d if i in F else 2*d for i,d in enumerate(ds))<N:
                    quad[ds]=False
    px,qx,ax,py,qy,by,xy = np.indices(shape,dtype=np.int8).reshape(7,-1)
    middle = tri[px,py,xy] & tri[qx,qy,xy]
    inside_pq = [middle & tri[px,qx,z] & tri[py,qy,z] for z in R]
    inside_ab = [quad[ax,xy,by,h] for h in R]
    stats = Counter()
    min_seam = len(reps)+1
    worst = None
    for bi,(pa,qa,pb,qb) in enumerate(product(R,repeat=4)):
        endpoints = tri[pa,px,ax] & tri[qa,qx,ax] & tri[pb,py,by] & tri[qb,qy,by]
        cm = boundary[bi]
        for z,h in product(R,repeat=2):
            if not (tri[pa,qa,z] and tri[pb,qb,z] and tri[pa,pb,h] and tri[qa,qb,h]):
                continue
            good = endpoints & inside_pq[z] & inside_ab[h]
            n = int(good.sum())
            if not n: continue
            stats["nonempty ordered augmented seam labelings"]+=1
            stats["augmented side labelings"]+=n
            stats["ordered augmented B6 labelings (includes completion multiplicity)"]+=n*n
            palettes = {cm & mask[i] for i in np.unique(ids[good])}
            minima = []
            for v in sorted(palettes,key=int.bit_count):
                if not any((w&v)==w for w in minima):
                    minima.append(v)
            stats["distinct palettes summed over seams"]+=len(palettes)
            stats["minimal palettes summed over seams"]+=len(minima)
            stats["unordered minimal-palette pairs checked"]+=len(minima)*(len(minima)+1)//2
            for i,v in enumerate(minima):
                for w in minima[:i+1]:
                    size = (v&w).bit_count()
                    if size<min_seam:
                        min_seam=size
                        worst=(pa,qa,pb,qb,z,h)
                    if not size:
                        def find(target):
                            return next(tuple(map(int,np.unravel_index(t,shape)))
                                        for t in np.flatnonzero(good) if cm&mask[ids[t]]==target)
                        print("FAILED integral gluing",k,worst,find(v),find(w),flush=True)
                        return
    print("k",k,"ordered boundary coloring orbits",len(reps),
          "minimum common orbits",min_seam,"first attaining seam",worst,
          "\n",dict(stats),flush=True)
check(1)
check(2)
```
