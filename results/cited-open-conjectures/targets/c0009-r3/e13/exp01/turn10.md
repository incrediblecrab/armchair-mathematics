```python
from collections import Counter
from itertools import combinations
from math import comb

# Check the lower-bound witness directly from the paper's definitions,
# independently of the SAT encoding, rank reduction, and path DP.
word = "100110033335365566669899898"
labels = tuple(map(int, word))
n = len(labels)
assert n == 27
blue = [[False] * n for _ in range(n)]
edges = []
for i, j in combinations(range(n), 2):
    d = abs(labels[i] - labels[j])
    if min(d, 11 - d) > 2:
        blue[i][j] = blue[j][i] = True
        edges.append((i, j))

path = (0, 8, 1, 7, 2, 6, 3, 5, 4)
orientations = (path, tuple(8 - i for i in path))
patterns = [tuple(zip(p, p[1:])) for p in orientations]
red_counts = [0, 0]
nines = fours = perimeters = 0
for q in combinations(range(n), 9):
    nines += 1
    for h, pattern in enumerate(patterns):
        red_counts[h] += all(not blue[q[i]][q[j]] for i, j in pattern)
for a, b, c, d in combinations(range(n), 4):
    fours += 1
    perimeters += blue[a][b] and blue[b][c] and blue[c][d] and blue[d][a]

print("K27 word:", word, "blue edges:", len(edges),
      "degree histogram:", dict(sorted(Counter(map(sum, blue)).items())))
print("nine-sets:", nines, "red counts [identity, reflection]:", red_counts)
print("four-sets:", fours, "blue perimeter count:", perimeters)
assert (nines, fours) == (comb(27, 9), comb(27, 4))
assert red_counts == [0, 0] and perimeters == 0

# Positive control for the cut and outsider conventions on a genuinely
# avoiding coloring with maximum degree 16.
controls = Counter()
for v in range(n):
    if sum(blue[v]) != 16:
        continue
    circular = list(range(v + 1, n)) + list(range(v))
    S = [u for u in circular if blue[v][u]]
    rank = {}
    for j in S:
        rank[j] = 1 + max((rank[i] for i in rank if blue[i][j]), default=0)
    assert Counter(rank.values()) == {1: 8, 2: 8}
    w = "".join("AB"[rank[u] - 1] for u in S)
    t = sum(u > v for u in S)
    assert S[t:] + [v] + S[:t] == sorted(S + [v])
    assert all(w[:k].count("A") >= w[:k].count("B") for k in range(17))
    for k, u in enumerate(circular):
        if blue[v][u]:
            continue
        before = {z for z in circular[:k] if blue[v][z] and blue[u][z]}
        after = {z for z in circular[k+1:] if blue[v][z] and blue[u][z]}
        assert not (before and after)
        assert {rank[z] for z in before | after} == {1, 2}
    controls[w, t] += 1
assert controls
print("degree-16 lower-witness anchors by (rank word, cut):", dict(sorted(controls.items())))
print("conjectured threshold:", (9 - 1) * (2 * 4 - 1) // 2)
```
