```python
from itertools import combinations, combinations_with_replacement
from math import comb

types = tuple(range(1, 28))
toggles = {
    1: (25, 26), 2: (7, 8), 3: (8,), 4: (6, 7, 8, 25, 26),
    5: (6, 7, 8, 9, 25, 26), 21: (25, 27),
    22: (25, 26, 27), 23: (25, 26),
}
flips = {(i, j) for i, js in toggles.items() for j in js}
B = [[(abs(i-j) < 5) ^ ((min(i, j), max(i, j)) in flips)
      for j in range(28)] for i in range(28)]

red_mc = blue_ap = checked = 0
for a, b, c, d, e, f in combinations(types, 6):
    checked += 1
    red_mc += not (B[a][b] or B[b][c] or B[c][d] or B[d][e] or B[e][f] or B[f][a])
    blue_ap += B[a][f] and B[b][f] and B[b][e] and B[c][e] and B[c][d]
assert (checked, red_mc, blue_ap) == (comb(27, 6), 0, 0)
print("Seed: sextuples, red MC6, blue AP6:", checked, red_mc, blue_ap)

# A proposed twofold cover of all types by blue cliques.
cover = [
    (1, 2, 3, 4, 5), (1, 4, 5, 25, 26), (6, 7, 8, 9, 10),
    (11, 12, 13, 14, 15), (16, 17, 18, 19, 20), (21, 22, 23, 24, 27),
    (2, 3, 6, 7, 8), (9, 10, 11, 12, 13), (14, 15, 16, 17, 18),
    (19, 20, 21, 22, 23), (24, 25, 26, 27),
]
assert all(B[i][j] for Q in cover for i, j in combinations(Q, 2))
assert all(sum(t in Q for Q in cover) == 2 for t in types)
print("Verified blue clique double cover:", cover)

excluded = 0
for direction in (1, -1):
    counts = []
    for cut in types:
        slots = tuple(1 + (cut-1 + direction*i) % 27 for i in range(28))
        assert slots[0] == slots[-1] == cut
        S = [[B[i][j] for j in slots] for i in slots]
        forbidden = {
            (a, b, c, d, e, f)
            for a in range(28)
            for f in range(a, 28) if S[a][f]
            for b in range(a, f+1) if S[b][f]
            for e in range(b, f+1) if S[b][e]
            for c in range(b, e+1) if S[c][e]
            for d in range(c, e+1) if S[c][d]
        }
        counts.append(len(forbidden))
        slot_cliques = [tuple(i for i, t in enumerate(slots) if t in Q) for Q in cover]
        assert all(sum(i in I for I in slot_cliques) == 2 for i in range(28))
        for I in slot_cliques:
            assert all(p in forbidden for p in combinations_with_replacement(I, 6))
        # If the capacities in I sum to at least 6, six vertices from I
        # realize one of those forbidden tuples. Thus each clique has mass <= 5.
        assert 2 * 28 > 5 * len(slot_cliques)
        excluded += 1
    print("Direction", direction, "raw blue tuple counts by cut:", counts)

print("Excluded direction/cut cases:", excluded)
print("Maximum avoiding family size:", 5 * len(cover) // 2, "(attained by seed)")
```
