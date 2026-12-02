```python
from collections import Counter
from functools import cache, reduce
from itertools import combinations
from operator import and_
from fractions import Fraction

n = 11
chords = [(i, j) for i, j in combinations(range(n), 2) if 1 < j-i < n-1]
bit = {c: 1 << k for k, c in enumerate(chords)}

@cache
def triangulate(i, j):
    if j-i <= 2:
        return (0,)
    return tuple(a | b | bit.get((i, k), 0) | bit.get((k, j), 0)
                 for k in range(i+1, j)
                 for a in triangulate(i, k) for b in triangulate(k, j))

T = set(triangulate(0, n-1))
assert len(chords) == 44 and len(T) == 4862
for t in T:
    edges = [c for c in chords if t & bit[c]]
    assert len(edges) == 8
    assert not any(a < c < b < d or c < a < d < b
                   for (a, b), (c, d) in combinations(edges, 2))

def rotate(t):
    return sum(bit[tuple(sorted(((a+1) % n, (b+1) % n)))]
               for a, b in chords if t & bit[a, b])

remaining = T.copy()
orbit_sizes = Counter()
while remaining:
    t = start = min(remaining)
    orbit = set()
    while t not in orbit:
        orbit.add(t)
        t = rotate(t)
    assert t == start and orbit <= remaining
    remaining -= orbit
    orbit_sizes[len(orbit)] += 1
print("rotation orbit size -> count:", dict(orbit_sizes))

ear = [bit[tuple(sorted(((i-1) % n, (i+1) % n)))] for i in range(n)]
E = sum(ear)
stars = [sum(bool(t & e) for t in T) for e in ear]
print("ear star sizes:", stars)
fans = {sum(bit[c] for c in chords if i in c) for i in range(n)}
assert len(fans) == n and fans <= T

# An exact zero row suffices to decide the entire nonnegative cover system.
f = sum(bit[c] for c in chords if 0 in c)
partners = sorted(t for t in T if not (t & f))
common = reduce(and_, partners)
print("fan:", hex(f), [c for c in chords if f & bit[c]])
print("disjoint partners:", len(partners), "common chords:",
      [c for c in chords if common & bit[c]])
assert set(partners) == {t for t in T if t & ear[0]}
assert common == ear[0]
print("ears covered by fan + one partner -> number of partners:",
      dict(sorted(Counter(((f | t) & E).bit_count() for t in partners).items())))

# Branch on the first uncovered ear, starting from the explicit fan.
nodes = Counter()
def complete(used, available, size):
    nodes[size] += 1
    missing = E & ~used
    if not missing:
        return 1
    pivot = missing & -missing
    return sum(complete(used | t, [u for u in available if not (u & t)], size+1)
               for t in available if t & pivot)

count = complete(f, partners, 1)
print("ear-complete blocks containing fan:", count, "search nodes:", dict(nodes))
assert count == 0

# Stronger certificate for arbitrary fractional covers, even with overcoverage:
# score(t) = 2 * number of ears + 7 * indicator(t is a fan).
# A fan-free disjoint block scores at most 22 by ear disjointness.
# A block with a fan is a singleton or pair: verify all such blocks directly.
score = {t: 2*(t & E).bit_count() + 7*(t in fans) for t in T}
max_with_fan = 0
for i in range(n):
    g = sum(bit[c] for c in chords if i in c)
    others = [t for t in T if not (g & t)]
    assert all(t & ear[i] for t in others)
    max_with_fan = max(max_with_fan, score[g],
                       max(score[g] + score[t] for t in others))
assert max_with_fan <= 22
print("maximum block score with fan:", max_with_fan,
      "fan-free block score bound:", 22)
print("total score:", sum(score.values()),
      "certified fractional cover weight lower bound:",
      Fraction(sum(score.values()), 22))
```
