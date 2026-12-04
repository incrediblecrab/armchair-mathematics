```python
import itertools as it
import math
from collections import Counter
import numpy as np

# Find the sharp distinct-support threshold for the Boolean projection,
# starting just below the already excluded 28 distinct vertices.
def cube(v):
    return sum(((v >> j) & 1) << (2*j) for j in range(5))

A = np.arange(1024, dtype=np.intp)
neg = A ^ ((A & 341) << 1)
sub = A[None,:] ^ neg[:,None] ^ ((A[None,:] & neg[:,None] & 341) << 1)

def coefficient(P,t):
    D = np.zeros((21,4,4,4,4,4), dtype=np.int64)
    D[(0,)*6] = 1
    for i,g in enumerate(P):
        g ^= ((t >> i) & 1) << 9
        shifts = tuple((g >> (2*j)) & 3 for j in range(5))
        h = min(i+1,20)
        D[1:h+1] += np.roll(D[:h],shifts,axis=(1,2,3,4,5))
    return int(D[(20,0,0,0,0,0)])

def solve20(P):
    n = len(P)
    b = sum(((g >> 8) & 1) << i for i,g in enumerate(P))
    D = np.empty((n+1,1024),dtype=np.uint32)
    D[0].fill(0)
    D[0,0] = 1
    basis, cuts, t = {}, [], 0
    for _ in range(n+1):
        G = [g ^ (((t >> i) & 1) << 9) for i,g in enumerate(P)]
        for i,g in enumerate(G):
            D[i+1] = D[i] | (D[i][sub[g]] << 1)
            if int(D[i+1,0]) & (1 << 20):
                break
        else:
            assert coefficient(P,t) == 0
            return t, len(cuts), 0
        m = u = 0
        k = 20
        for j in range(i,-1,-1):
            if not (int(D[j,u]) >> k & 1):
                m |= 1 << j
                u = int(sub[G[j],u])
                k -= 1
        assert k == u == 0 and m.bit_count() == 20
        sums = [sum((g >> (2*j)) & 3 for l,g in enumerate(P) if m >> l & 1)
                for j in range(5)]
        assert all(x%4 == 0 for x in sums[:4]) and sums[4]%2 == 0
        d = 1 ^ ((sums[4]//2) & 1)
        assert ((t&m).bit_count() & 1) != d
        row, trace = m, 1 << len(cuts)
        cuts.append((row,d))
        while row and (p := row.bit_length()-1) in basis:
            v,e,c = basis[p]
            row ^= v
            d ^= e
            trace ^= c
        if not row:
            lhs = rhs = 0
            for j,(v,e) in enumerate(cuts):
                if trace >> j & 1:
                    lhs ^= v
                    rhs ^= e
            assert lhs == 0 and rhs == d == 1
            return None,len(cuts),trace.bit_count()
        basis[row.bit_length()-1] = row,d,trace
        t = 0
        for p,(v,e,_) in sorted(basis.items()):
            if ((t & v).bit_count() & 1) != e:
                t |= 1 << p
    raise AssertionError("rank bound exceeded")

# Encode a deleted-vertex set by first-four sites with both vertices
# deleted (D), sites with one deleted (S), and its last bit on S (B).
# Act on D,S by signed coordinate permutations of the four-cube. On B
# also allow addition of any affine binary function of the site: it lifts
# to a last-coordinate shear/translation, preserving 20-term zero sums.
p = np.array([[sum(((x >> order[j]) & 1) << j for j in range(4)) ^ f
               for x in range(16)]
              for order in it.permutations(range(4)) for f in range(16)],
             dtype=np.intp)
perm = np.zeros((len(p),65536), dtype=np.uint16)
for j in range(16):
    z = 1 << j
    perm[:,z:2*z] = perm[:,:z] | (1 << p[:,j,None]).astype(np.uint16)
aff = np.array([sum((((x & a).bit_count() ^ c) & 1) << x for x in range(16))
                for a in range(16) for c in range(2)],dtype=np.uint16)
allp = np.arange(len(p))
by_size = [[m for m in range(65536) if m.bit_count() == s] for s in range(17)]

def subsets(m):
    s = m
    while True:
        yield s
        if not s:
            break
        s = (s-1) & m

def orbits(h):
    for d in range(h//2+1):
        s = h-2*d
        seenD = set()
        for D in by_size[d]:
            if D in seenD:
                continue
            o = perm[:,D]
            seenD.update(map(int,o))
            g = allp[o == D]
            wD = len(p)//len(g)
            seenS = set()
            for S in by_size[s]:
                if S & D or S in seenS:
                    continue
                o = perm[g,S]
                seenS.update(map(int,o))
                gg = g[o == S]
                wS = len(g)//len(gg)
                deltas = np.unique(aff & S)
                seenB = set()
                for B in subsets(S):
                    if B in seenB:
                        continue
                    orbit = np.unique(perm[gg,B,None] ^ deltas[None,:])
                    seenB.update(map(int,orbit))
                    H = tuple(x for x in range(32) if
                              D >> (x%16) & 1 or
                              (S >> (x%16) & 1 and (B >> (x%16) & 1) == x//16))
                    assert len(H) == h
                    yield H,wD*wS*len(orbit)

for h in (5,6,7,8,9):
    counts, weights, cuts, proofs = Counter(), Counter(), Counter(), Counter()
    best = None
    for H,w in orbits(h):
        P = [cube(v) for v in range(32) if v not in H]
        t,nc,pc = solve20(P)
        status = "excluded" if t is None else "avoiding core"
        counts[status] += 1
        weights[status] += w
        cuts[nc] += 1
        if t is None:
            proofs[pc] += 1
        elif best is None or H < best[0]:
            best = H,hex(t),w,coefficient(P,t)
    assert sum(weights.values()) == math.comb(32,h)
    print("Distinct vertices:",32-h,"orbit counts:",dict(counts),
          "labelled counts:",dict(weights),"cut range:",(min(cuts),max(cuts)),
          "conflict-size histogram:",sorted(proofs.items()),flush=True)
    if best is not None:
        print("First avoiding core (deleted vertices, lift mask on ascending retained vertices,"
              " orbit weight, exact N20):",best,
              "This is shorter than 35, not a counterexample.",flush=True)
        break
```
