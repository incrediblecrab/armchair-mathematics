```python
from itertools import combinations_with_replacement, groupby, product
from math import comb, prod
import numpy as np

profiles = [(3,3,3,3,1,1), (3,3,3,2,2,1), (3,3,2,2,2,2)]
powers = 5 ** np.arange(6)
digits = (np.arange(625)[:, None] // powers[:4] % 5).astype(np.int16)
sub4 = (((digits[:, None, :] - digits[None, :, :]) % 5) @ powers[:4]).astype(np.int32)

def sub(a, b):
    # Subtract packed base-five vectors without borrowing.
    return sub4[a % 125, b % 125] + 125 * sub4[a // 125, b // 125]

def heights(caps):
    sizes = [len(list(g)) for _, g in groupby(caps)]
    reps = set()
    for blocks in product(*(combinations_with_replacement(range(5), n) for n in sizes)):
        reps.add(min(tuple(v for block in blocks for v in sorted(u*x % 5 for x in block))
                     for u in (1, 2, 3, 4)))
    return sorted(reps)

def experiment(caps):
    M = np.array(list(product(*(range(c+1) for c in caps))), dtype=np.int8)
    J = M.sum(axis=1).astype(np.int8)
    Z = heights(caps)
    logs = np.zeros(17, dtype=np.int8)
    logs[[1,2,4,8,16]] = np.arange(5)
    cache = {}
    fallback = holes = maxbad = 0

    for ztuple in Z:
        z = np.array(ztuple, dtype=np.int8)
        nz = np.flatnonzero(z)
        p = int(nz[0]) if nz.size else -1
        if p not in cache:
            free = [i for i in range(6) if i != p]
            H = np.zeros((5**len(free), 6), dtype=np.int8)
            H[:, free] = np.arange(len(H))[:, None] // powers[:len(free)] % 5
            bits = np.left_shift(np.uint8(1), ((M @ H.T) % 5).astype(np.uint8))
            cache[p] = free, H, bits
        free, H, bits = cache[p]
        zero = np.flatnonzero((M @ z) % 5 == 0)
        j = J[zero]
        mid = zero[(j >= 6) & (j <= 10)]

        # w_i is an extra's ith barycentric coordinate; h_i = w_i - 1.
        # If h_i*m=t_i for 6<=j<=10, take 10-j copies of vertex i.
        # Four picks from the opposite edge realize every remaining residue.
        covered = np.bitwise_or.reduce(bits[mid], axis=0, initial=np.uint8(0))
        bad = np.flatnonzero(((covered[:,None] >> np.arange(5)) & 1).ravel() == 0)
        maxbad = max(maxbad, len(bad))
        if not len(bad):
            continue

        # A shear by z does not change any dot product on 'zero'. Normalize
        # each h_i to vanish at p. Their sum is the normalized constant -2.
        K = np.full(6, -2, dtype=np.int16)
        if p >= 0:
            K += 2 * pow(int(z[p]), -1, 5) * z
        totalkey = 5 * int((K[free] % 5) @ powers[:len(free)]) + 4
        present = np.zeros(5*len(H), dtype=bool)
        present[bad] = True
        complements = sub(totalkey, bad)
        # Each key packs (row index, target digit). For each admissible m,
        # r is the unique required number of copies of that triangle vertex.
        dot = logs[bits[np.ix_(zero, bad // 5)]].T
        r = ((bad % 5).astype(np.int8)[:,None] - dot - j) % 5
        for a, ka in enumerate(bad):
            third = sub(complements[a], bad[a:])
            ix = a + np.flatnonzero((third >= bad[a:]) & present[third])
            if not len(ix):
                continue
            fallback += len(ix)
            # Sort the three keys by triangle permutation symmetry. For the
            # first two as vertices 1,2, the exact remaining count at 0 is d.
            d = 14 - j - r[a] - r[ix]
            missed = ix[~np.any((d >= 0) & (d <= 4), axis=1)]
            for b in missed[:max(0, 3-holes)]:
                kb = bad[b]
                x, y = (H[ka//5]+1) % 5, (H[kb//5]+1) % 5
                t1, t2 = int(ka % 5), int(kb % 5)
                # Independent indexed coefficient directly from multiplicities.
                count = 0
                for m, n in zip(M.tolist(), J.tolist()):
                    if sum(v*w for v,w in zip(m,ztuple)) % 5:
                        continue
                    r1 = (t1 - sum(v*int(w) for v,w in zip(m,x))) % 5
                    r2 = (t2 - sum(v*int(w) for v,w in zip(m,y))) % 5
                    r0 = 14 - n - r1 - r2
                    if 0 <= r0 <= 4:
                        count += (comb(4,r0)*comb(4,r1)*comb(4,r2)
                                  * prod(comb(c,v) for c,v in zip(caps,m)))
                assert count == 0
                print("QUOTIENT HOLE", caps, list(zip(x.tolist(),y.tolist(),ztuple)),
                      "target", (t1,t2,0), "indexed N14", count, flush=True)
            holes += len(missed)
    print("profile", caps, "height representatives", len(Z),
          "max bad row-target keys", maxbad, "triples requiring exact completion", fallback,
          "missed triples", holes, flush=True)

for profile in profiles:
    experiment(profile)
```
