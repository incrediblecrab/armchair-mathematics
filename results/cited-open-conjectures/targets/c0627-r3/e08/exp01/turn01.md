```python
from itertools import combinations, combinations_with_replacement
from collections import Counter

# In one four-free parity fibre, at most one lift is repeated, at most
# three times. Distinct unordered pairs of distinct lifts have distinct
# divided sums; a repeated lift adds one more divided sum. Different
# fibres must use disjoint divided-sum labels in F_2^6.
def cost(n):
    from math import comb
    if n <= 1:
        return 0
    return 1 + comb(max(1, n - 2), 2)

# A four-free fibre has <=9 distinct lifts: after translation to include
# 0, ten distinct lifts would give a binary [9,>=3,>=5] code, violating
# Griesmer. Thus multiplicity <=11.
def profiles(s):
    return [p for p in combinations_with_replacement(range(1, 12), s)
            if sum(p) == 46 and sum(map(cost, p)) <= 64]

print("costs", [cost(i) for i in range(1, 12)])
for s in range(1, 9):
    print("sites", s, "admissible sorted profiles", len(profiles(s)))

# On an affine frame of seven vertices, the edges of any spanning tree
# give a direction basis. Build one ordinary tree and two copies of a
# second tree; each tree's degrees are 1 + its Pruefer multiplicities.
def tree(word):
    deg = [1 + word.count(i) for i in range(7)]
    edges = []
    for i in word:
        j = next(j for j in range(7) if deg[j] == 1)
        edges.append((i, j))
        deg[i] -= 1
        deg[j] -= 1
    edges.append(tuple(i for i in range(7) if deg[i] == 1))
    return edges

def frame_packing(m):
    if min(m) < 3 or sum(m) < 36:
        return False
    r = [a - 3 for a in m]
    double = [i for i in range(7) for _ in range(r[i] // 2)][:5]
    if len(double) < 5:
        return False
    for i in double:
        r[i] -= 2
    ordinary = [i for i in range(7) for _ in range(r[i])][:5]
    assert len(ordinary) == 5
    edges = tree(ordinary) + 2 * tree(double)
    used = Counter(i for e in edges for i in e)
    assert len(edges) == 18 and all(used[i] <= m[i] for i in range(7))
    return True

# Eight distinct affinely spanning sites have a unique affine dependency.
# Its support (the circuit) has size 4, 6, or 8. Permutations within
# the circuit and within its complement give precisely the profile orbits.
hard = []
for c in (4, 6, 8):
    counts = Counter()
    groups = Counter()
    for p in profiles(8):
        for a in sorted(set(combinations(p, c))):
            b = tuple(sorted((Counter(p) - Counter(a)).elements()))
            counts["orbits"] += 1
            if any(frame_packing(a[:i] + a[i+1:] + b) for i in range(c)):
                counts["explicit_packing"] += 1
            elif b and min(b) < 3:
                # The remaining seven sites lie in an affine hyperplane.
                # Each of the three direction bases must cross its cut.
                counts["proved_no_packing"] += 1
                groups[(min(b), sum(map(cost, a+b)))] += 1
                hard.append((a, b))
            else:
                counts["unclassified"] += 1
    print("circuit", c, dict(counts), "hard by (cut size,label cost)", sorted(groups.items()))
print("hard examples (circuit multiplicities, other multiplicities):", hard[:8])
```
