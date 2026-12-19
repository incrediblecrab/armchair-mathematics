```python
from itertools import product, combinations, permutations
from collections import Counter
from functools import lru_cache
import numpy as np

# All coordinates are doubled. Group-element order: identity, fix x, fix y, fix z.
G = ((1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1))
def orbit(v):
    return tuple(sorted({tuple(x*s for x,s in zip(v,g)) for g in G}))
def parity(v):
    return sum((x % 2) << j for j,x in enumerate(v))
def points(r, C):
    return [v for v in product(range(-r,r+1), repeat=3) if parity(v) in C]
def fourier(t):
    d,x,y,z = map(int,t)
    n = (d+x+y+z, d+x-y-z, d-x+y-z, d-x-y+z)
    assert all(v % 4 == 0 for v in n), (t,n)
    return tuple(v//4 for v in n)

@lru_cache(None)
def triples(n):
    return np.array(list(combinations(range(n),3)), dtype=np.int64)
def facets(V):
    # Every supporting plane contains three affinely independent input points.
    T = triples(len(V))
    p,q,r = V[T[:,0]], V[T[:,1]], V[T[:,2]]
    N = np.cross(q-p,r-p)
    h = (p*N).sum(axis=1)
    D = N @ V.T - h[:,None]
    nz = N.any(axis=1)
    N = np.vstack((N[nz & (D.max(axis=1)<=0)], -N[nz & (D.min(axis=1)>=0)]))
    N //= np.gcd.reduce(abs(N),axis=1)[:,None]
    N = np.array(sorted(set(map(tuple,N))),dtype=np.int64)
    H = (N @ V.T).max(axis=1)
    return N,H

def run(C):
    ps = points(4,C)
    O = sorted({orbit(p) for p in ps if any(p)})
    oid = {p:i for i,o in enumerate(O) for p in o}
    def vertices(k):
        return np.array([p for i in k for p in O[i]], dtype=np.int64)
    def seeds(k):
        return [O[i][0] for i in k]

    # Odd sign changes all induce the same map on G-orbits.
    maps = []
    for perm in permutations(range(3)):
        for s in (1,-1):
            xs = [tuple(s*o[0][j] for j in perm) for o in O]
            if all(x in oid for x in xs):
                maps.append(tuple(oid[x] for x in xs))
    maps = sorted(set(maps))
    def images(k):
        return {tuple(sorted(m[i] for i in k)) for m in maps}

    # This one grid contains A, 2A and A+B, including nonsums of lattice points.
    grid = np.array(points(8,C), dtype=np.int64)
    fullmask = (1 << len(grid))-1
    @lru_cache(maxsize=65536)
    def halfspace(a,b,c,h):
        inside = grid @ np.array((a,b,c), dtype=np.int64) <= h
        return int.from_bytes(np.packbits(inside,bitorder="little").tobytes(),"little")
    def count(N,H):
        mask = fullmask
        for (a,b,c),h in zip(N,H):
            mask &= halfspace(int(a),int(b),int(c),int(h))
        return mask.bit_count()

    hulls, valid, missing = Counter(), Counter(), Counter()
    layers = {}
    lowest = None
    for size in (1,2,3):
        seen = set()
        for k in combinations(range(len(O)),size):
            if k in seen:
                continue
            equiv = images(k)
            seen.update(equiv)
            V = vertices(k)
            R = V.max(axis=0)
            if min(R)==0:
                continue
            N,H = facets(V)
            incidence = (N @ V.T == H[:,None])
            if min(incidence.sum(axis=0)) < 3:
                continue  # Redundant generator; hull counted with its true vertex orbits.
            hulls[size] += len(equiv)
            # Only facets normal to an axis can have a nontrivial stabilizer.
            # The fixed lattice on each axis has step 2 in doubled coordinates.
            if any(r%2 and (V[:,j]==r).sum()>=3 for j,r in enumerate(R)):
                continue
            valid[size] += len(equiv)
            c1,c2 = count(N,H),count(N,2*H)
            D = c2-4*c1+6
            mult = fourier((D,*(2*R-1)))
            lowest = min(mult) if lowest is None else min(lowest,*mult)
            if min(mult)<0:
                print("NEGATIVE LAYER",C,seeds(k),c1,c2,mult,flush=True)
            if 0 not in mult[1:]:
                continue
            missing[size] += len(equiv)
            for w in equiv:
                Rw = tuple(map(int,vertices(w).max(axis=0)))
                mw = fourier((D,*(2*r-1 for r in Rw)))
                absent = sum(1<<j for j in range(3) if mw[j+1]==0)
                bad = sum((r%2)<<j for j,r in enumerate(Rw))
                layers[w] = (absent,bad,Rw,c1,c2,mw)
    print("C",C,"seed orbits",len(O),"distinct full hulls / face-valid / missing by 1,2,3 orbits",
          *[tuple(d[i] for i in (1,2,3)) for d in (hulls,valid,missing)],
          "minimum layer multiplicity",lowest,flush=True)

    @lru_cache(None)
    def geom(k):
        V = vertices(k)
        N,H = facets(V)
        F = (N @ V.T == H[:,None]).astype(np.int64)
        I,J = np.where(np.triu(F.T @ F >= 2,k=1))
        E = V[I]-V[J]
        E //= np.gcd.reduce(abs(E),axis=1)[:,None]
        E = np.array(sorted({min(tuple(u),tuple(-u)) for u in E}),dtype=np.int64)
        return V,N,E
    def sum_count(k,l):
        V,N,E = geom(k)
        V2,N2,E2 = geom(l)
        # A sum facet is supported by a layer facet or by two nonparallel edges.
        cross = np.cross(E[:,None,:],E2[None,:,:]).reshape(-1,3)
        cross = cross[cross.any(axis=1)]
        cross //= np.gcd.reduce(abs(cross),axis=1)[:,None]
        dirs = np.vstack((N,N2,cross,-cross))
        dirs = np.array(sorted(set(map(tuple,dirs))),dtype=np.int64)
        return count(dirs,(dirs @ V.T).max(axis=1)+(dirs @ V2.T).max(axis=1))

    keys = sorted(layers)
    idx = {k:i for i,k in enumerate(keys)}
    acts = [tuple(idx[tuple(sorted(m[t] for t in k))] for m in maps) for k in keys]
    categories = Counter((a,b) for a,b,*_ in layers.values())
    sharing = eligible = 0
    for i,((a,b),n) in enumerate(categories.items()):
        for j,((aa,bb),nn) in enumerate(categories.items()):
            if j<i or not a&aa:
                continue
            inc = n*(n-1)//2 if j==i else n*nn
            sharing += inc
            if not b&bb:
                eligible += inc

    hist, whist = Counter(), Counter()
    representatives = 0
    best = None
    for i,k in enumerate(keys):
        if any(m[i]<i for m in acts):
            continue
        a,b,R,n1,n2,ma = layers[k]
        for j in range(i+1,len(keys)):
            l = keys[j]
            aa,bb,S,p1,p2,mb = layers[l]
            if not a&aa or b&bb:
                continue
            eq = {tuple(sorted((m[i],m[j]))) for m in acts}
            if min(eq)!=(i,j):
                continue
            representatives += 1
            q = sum_count(k,l)
            XA = (n1,*(2*(r//2)+1 for r in R))
            XB = (p1,*(2*(s//2)+1 for s in S))
            XS = (q,*(2*((r+s)//2)+1 for r,s in zip(R,S)))
            W = tuple(z-x-y+1 for x,y,z in zip(XA,XB,XS))
            wm = fourier(W)
            assert W[1:] == (0,0,0) and min(wm)>=0
            shared = [c+1 for c in range(3) if (a&aa)>>c&1]
            val = min(ma[c]+mb[c]+wm[c]-1 for c in shared)
            hist[val] += len(eq)
            whist[wm[shared[0]]] += len(eq)*len(shared)
            example = (val,seeds(k),seeds(l),XA,XB,XS,n2,p2,ma,mb,W,shared)
            if best is None or val<best[0]:
                best = example
            if val<0:
                print("NEGATIVE CAYLEY CANDIDATE",C,example,flush=True)
    assert sum(hist.values())==eligible
    print("C",C,"distinct pairs sharing / eligible / simultaneous symmetry reps",
          sharing,eligible,representatives,"Cayley multiplicity histogram (pairs)",sorted(hist.items()),
          "W multiplicity histogram (pair,shared character)",sorted(whist.items()),
          "minimizer (value,doubled seeds A,B,counts A,B,A+B,identity counts 2A,2B,"
          "layer multiplicities A,B,W traces,shared character indices)",best,flush=True)
    halfspace.cache_clear()
    geom.cache_clear()

# The three weight-two line codes are coordinate permutations of one another.
for code in ((0,), (0,3), (0,7), (0,3,5,6)):
    run(code)
```
