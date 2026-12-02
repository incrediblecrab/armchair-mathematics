```python
from collections import defaultdict
from itertools import combinations
from math import comb

# Drop x_0 (the coordinate sum is zero), then encode the remaining
# coordinates in base 16. Differences of two k-sums have digits of
# magnitude at most 2k < 16 for k <= 5, so equality of codes is exact.
b = [16**i for i in range(4)]
c = [16**i for i in range(4, 8)]
tree = [x for i in range(4) for x in (b[i], -b[i], b[i]-c[i], c[i]-b[i])]
pairs = list(combinations(range(4), 2))

for pattern in ("cc", "cb"):
    groups = defaultdict(list)
    for mask in range(64):
        # Bit zero means c_i -> c_j or c_i -> b_j, in lexicographic pair order.
        chords = [(-1 if mask & (1 << q) else 1) *
                  (c[i] - (c[j] if pattern == "cc" else b[j]))
                  for q, (i, j) in enumerate(pairs)]
        A = [0] + tree + chords
        assert len(set(A)) == 23
        S, L = {0}, [1]
        for k in range(1, 6):
            S = {v + a for v in S for a in A}
            L.append(len(S))
        h = [sum((-1)**j * comb(9, j) * L[i-j] for j in range(i+1))
             for i in range(6)]
        assert h[5] == h[3]
        gamma = []
        for i in range(5):
            gamma.append(h[i] - sum(comb(8-2*j, i-j)*g
                                    for j, g in enumerate(gamma)))
        assert gamma[:2] == [1, 6] and gamma[2] == L[2]-235
        groups[tuple(gamma), tuple(L)].append(mask)

    print(pattern, "distinct vectors:", len(groups))
    for (g, L), masks in sorted(groups.items()):
        print("gamma", g, "L(0..5)", L, "multiplicity", len(masks),
              "first mask", masks[0])
        if min(g) < 0:
            print("  negative masks:", masks)
    assert sum(map(len, groups.values())) == 64
```
