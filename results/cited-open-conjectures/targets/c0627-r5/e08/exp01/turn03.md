```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import reduce
from operator import xor

def xs(a):
    return reduce(xor, a, 0)

def matchings(ids, n):
    if not ids:
        yield ()
        return
    i, *rest = ids
    for k, j in enumerate(rest):
        for p in matchings(rest[:k] + rest[k+1:], n):
            yield (n*i+j,) + p

for r in (2, 3, 4, 5):
    Q, n = 1 << r, 2*r-1
    full = (1 << Q)-1
    nz = full ^ 1
    orth = [sum(1 << h for h in range(1,Q) if (h & v).bit_count()%2 == 0)
            for v in range(Q)]
    match = [p for s in range(n)
             for p in matchings([i for i in range(n) if i != s], n)]
    choose = list(combinations(range(n),r))
    minima = [Q, Q]
    holes = Counter()
    count = 0

    # Every spanning profile has an affine basis, normalized here.
    # Unlike orbit counts, these counts may include equivalent tails.
    for tail in combinations_with_replacement(range(Q), r-2):
        a = (0,) + tuple(1 << i for i in range(r)) + tail
        x = xs(a)
        w = tuple(v ^ x for v in a)
        tab = [orth[i ^ j] for i in w for j in w]
        H = 0
        for p in match:
            mask = nz
            for ij in p:
                mask &= tab[ij]
            if mask.bit_count() == 1:
                H |= mask

        # Test simultaneous detection, not merely detection of each e.
        detects = [H & ~orth[e] for e in range(Q)]
        shared = min((detects[e] & detects[f]).bit_count()
                     for e in range(1,Q) for f in range(e,Q))
        assert shared >= 1
        minima[0] = min(minima[0],shared)

        # One endpoint per pair attains a whole affine hyperplane in
        # Sigma_{r-1} = Sigma_r. Check the actual layer independently.
        covered = 0
        for h in range(1,Q):
            if (H >> h) & 1:
                odd = sum((h & v).bit_count()%2 for v in w)
                assert odd%2 == 0
                covered |= (orth[h] | 1) if odd%4 == 0 else (nz ^ orth[h])
        actual = sum(1 << v for v in {xs(w[i] for i in c) for c in choose})
        assert covered & ~actual == 0 and (full ^ covered).bit_count() <= 1
        holes[((full ^ covered).bit_count(), (full ^ actual).bit_count())] += 1

        # Check the proposed induction for simultaneous detection. Pick
        # one even affine relation. For every cross-support pair with
        # difference d != 0, deleting the pair and projecting modulo d
        # must preserve full affine span in the quotient.
        if tail:
            v = tail[0]
            rel = (1-(v.bit_count()%2),) + tuple((v>>j)&1 for j in range(r))
            rel += (1,) + (0,)*(len(tail)-1)
            assert sum(rel)%2 == 0 and xs(w[i] for i in range(n) if rel[i]) == 0
            dirs = set()
            for i,j in combinations(range(n),2):
                d = w[i] ^ w[j]
                if not d or rel[i] == rel[j]:
                    continue
                dirs.add(d)
                rem = [v for k,v in enumerate(w) if k not in (i,j)]
                ann = orth[d]
                for v in rem[1:]:
                    ann &= orth[v ^ rem[0]]
                assert ann == 0
            assert reduce(int.__and__, (orth[d] for d in dirs), nz) == 0
            minima[1] = min(minima[1],len(dirs))
        count += 1

    print("r", r, "basis-normalized tails", count,
          "minimum common detecting normals", minima[0],
          "minimum distinct good cross directions", minima[1] if r >= 3 else None,
          "holes (matching cover, actual Sigma_r):", sorted(holes.items()), flush=True)
```
