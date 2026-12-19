```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

# Classify the unresolved high-bit lifts of the 8-, 9-, and 10-type
# cores from turn 3. Each core type supplies three packets of eight
# reduced terms. A 4- or 20-packet zero disqualifies every extension.
# The other formal types are not assumed absent or merged.
def xorall(xs):
    a = 0
    for x in xs:
        a ^= x
    return a

def parity_orbits(n, r):
    # Odd barycentric masks with respect to the affine basis 0,e1,...,er.
    verts = [x for x in range(1 << (r+1)) if x.bit_count() % 2]
    extra = [x for x in verts if x.bit_count() > 1]
    pool = set(combinations(extra, n-r-1))
    transforms = []
    for perm in permutations(range(r+1)):
        transforms.append({x: xorall(1 << perm[i] for i in range(r+1)
                                     if x >> i & 1) for x in extra})
    while pool:
        a = min(pool)
        orb = {tuple(sorted(f[x] for x in a)) for f in transforms}
        pool.difference_update(orb)
        yield a, len(orb)

def allowed_images(r, extra):
    basis = [1 << i for i in range(r+1)]
    bary = basis + list(extra)
    p = [v >> 1 for v in bary]
    n = len(p)
    # A type is selected 0,1,2,3 times, i.e. indicator(U)+2*indicator(Z).
    # All Z, including those meeting U, are admissible.
    layers = [{xorall(c) for c in combinations(p,j)} for j in range(n+1)]
    d = len(extra)
    allow = np.ones((1 << d,32), dtype=np.bool_)
    for m in range(1 << d):
        ext = [extra[i] for i in range(d) if m >> i & 1]
        piv = xorall(ext)
        U = ext + [x for x in basis if piv & x]
        assert len(U) % 2 == 0 and xorall(U) == 0
        carry = sum(((sum(v >> (j+1) & 1 for v in U)//2) % 2) << j
                    for j in range(r))
        for t in (4,20):
            z = (t-len(U))//2
            if 0 <= z <= n:
                for s in layers[z]:
                    allow[m,carry ^ s] = False
    return p, allow

grids = {}
def high_lifts(A):
    # Zero the high bits on the affine basis by a translation and a
    # shear I+2M. The remaining d high labels are arbitrary F2^5 words.
    # Solve all linear-image restrictions, not just full-layer screens.
    d = (len(A)-1).bit_length()
    if not A[0,0] or np.any(~A.any(axis=1)):
        return 0, None
    if d not in grids:
        idx = np.arange(32**(d-1),dtype=np.int32)
        h = [((idx >> (5*i)) & 31).astype(np.uint8) for i in range(d-1)]
        x = [np.zeros(idx.size,dtype=np.uint8)]
        for col in h:
            x += [v ^ col for v in x]
        grids[d] = h,x
    h,x = grids[d]
    good = np.ones(len(x[0]),dtype=np.bool_)
    mid = 1 << (d-1)
    for m in range(1,mid):
        good &= A[m,x[m]]
    ix = np.flatnonzero(good)
    if not ix.size:
        return 0,None
    # Bit j denotes an admissible value j of the final high label.
    options = np.full(ix.size,0xffffffff,dtype=np.uint32)
    for m in range(mid):
        row = A[mid+m]
        if not row.all():
            tab = np.array([sum(1 << j for j in range(32) if row[j^v])
                            for v in range(32)],dtype=np.uint32)
            options &= tab[x[m][ix]]
            if not options.any():
                return 0,None
    counts = np.unpackbits(options.view(np.uint8)).sum()
    t = int(np.flatnonzero(options)[0])
    mask = int(options[t])
    example = [int(col[ix[t]]) for col in h] + [(mask & -mask).bit_length()-1]
    return int(counts),example

def indexed_check(p, high):
    F = np.zeros((21,4,4,4,4,4),dtype=np.int64)
    F[(0,)*6] = 1
    for a,h in zip(p,high):
        g = tuple(((a>>j)&1) + 2*((h>>j)&1) for j in range(5))
        for _ in range(3):
            F[1:] += np.roll(F[:-1],g,axis=(1,2,3,4,5))
    return int(F[(4,0,0,0,0,0)]),int(F[(20,0,0,0,0,0)])

for n,r in [(8,3),(8,4),(8,5),(9,4),(9,5),(10,5)]:
    H = Counter()
    survivor = None
    largest = 0
    for extra,weight in parity_orbits(n,r):
        p,A = allowed_images(r,extra)
        count,h = high_lifts(A)
        H["basis-permutation orbits"] += 1
        H["normalized parity configurations"] += weight
        H["normalized parity configurations admitting an avoider"] += weight*bool(count)
        H["all high assignments"] += weight*32**len(extra)
        H["high assignments avoiding both"] += weight*count
        largest = max(largest,count)
        if count and survivor is None:
            high = [0]*(r+1)+h
            check = indexed_check(p,high)
            assert check == (0,0)
            survivor = (p,high,check)
        elif not count:
            assert indexed_check(p,[0]*n) != (0,0)
    print("n,r:",n,r,dict(H),"max avoiding lifts at fixed parity:",largest,
          "first unresolved packet core (p,h,(N4,N20)):",survivor,flush=True)
```
