```python
from itertools import combinations
from functools import cache
from collections import Counter
import numpy as np

def edge(s):
    return sum(1 << int(i) for i in s)

base = [edge(s) for s in "16 01 23 45 24 12 02 13 34 26".split()] + [0b0010111]
extra = "03 14 25 35 46 56".split()
prior = [(52,1294,2157),(80,1911,3103),(80,1903,3079),(66,1591,2603),
         (106,2502,3961),(72,1780,2954),(72,1761,2910),(54,1357,2278),
         (90,2185,3561),(84,2012,3275),(92,2214,3623),(102,2411,3869),
         (92,2181,3532),(116,2692,4271),(92,2181,3532)]
totals = Counter()
depths = {5: Counter(), 6: Counter()}

for pair, expected in zip(combinations(extra, 2), prior, strict=True):
    col = base + list(map(edge, pair))
    n = len(col)
    E = (1 << n)-1
    sets = np.arange(E+1)
    sizes = np.array([s.bit_count() for s in range(E+1)])
    # Projection to coordinates 0,...,5 identifies the even-weight space with F_2^6.
    kernels = [sum(1 << i for i,v in enumerate(col) if not ((v & a).bit_count() % 2))
               for a in range(64)]
    closure = np.full(E+1, E)
    annihilators = np.zeros(E+1, dtype=int)
    for K in kernels:
        inside = (sets & ~K) == 0
        closure[inside] &= K
        annihilators += inside
    assert np.all((annihilators & (annihilators-1)) == 0) and annihilators[E] == 1
    rank = np.array([7-int(k).bit_length() for k in annihilators])
    levels = [[int(s) for s in sets[(closure == sets) & (rank == j)]] for j in range(7)]

    # One simultaneous round: add the missing member of every short circuit
    # already contained except for that member. Iterate to the least 4-closed set.
    grow = sets.copy()
    for I in sets[(sizes >= 2) & (sizes <= 5) & (rank == sizes-1)]:
        I = int(I)
        bits = [1 << i for i in range(n) if I & (1 << i)]
        if all(rank[I ^ b] == len(bits)-1 for b in bits):
            for b in bits:
                grow[(sets & I) == (I ^ b)] |= b
    hull = sets.copy()
    rounds = np.zeros(E+1, dtype=int)
    for s in range(E, -1, -1):
        if grow[s] != s:
            hull[s] = hull[grow[s]]
            rounds[s] = 1 + rounds[grow[s]]
    proper_blocks = set(sets[(sets != E) & (hull == sets) & (rank >= 5)])
    binaries = set(levels[5])
    assert binaries <= proper_blocks

    failures = []
    for r in (5,6):
        ii = (rank == r) & (sizes == r)
        bad = ii & (hull != closure)
        failures.append(int(bad.sum()))
        depths[r].update(map(int, rounds[ii & ~bad]))
        totals[f"rank{r}_independent_sets"] += int(ii.sum())
        totals[f"rank{r}_hull_failures"] += int(bad.sum())
    totals["binary_hyperplanes"] += len(binaries)
    totals["extra_proper_blocks"] += len(proper_blocks-binaries)

    # Independent gamma computation: count maximal chains by stable ascent
    # set, forbidding an ascent at the last comparison (Theorem 4.9).
    covers = {}
    for j in range(6):
        for F in levels[j]:
            covers[F] = [(G, (G ^ F) & -(G ^ F)) for G in levels[j+1] if F & ~G == 0]
    @cache
    def walk(F, last, prev_ascent):
        if F == E:
            return (1,0,0)
        counts = [0,0,0]
        for G, label in covers[F]:
            ascent = label > last
            if ascent and (prev_ascent or G == E):
                continue
            child = walk(G, label, ascent)
            if ascent:
                assert child[2] == 0
            for k in range(3-ascent):
                counts[k+ascent] += child[k]
        return tuple(counts)
    gamma = walk(0, 1 << n, False)
    assert gamma == expected, (pair, gamma, expected)
    print("/".join(pair), "binary hyperplanes", len(binaries), "extra proper blocks",
          len(proper_blocks-binaries), "5/6-basis hull failures", *failures, flush=True)

print("Totals:", dict(totals))
print("Successful basis hulls by number of simultaneous rounds:",
      {r:dict(sorted(c.items())) for r,c in depths.items()})
print("All 15 gamma triples independently reproduced by minimum-label chains.")
```
