```python
from collections import Counter
from functools import cache
from itertools import combinations, permutations

blue = tuple(tuple((a - b) % 8 in (1, 4, 7) for b in range(8)) for a in range(8))

def longest(w):
    # For a red i<j, F(i,j) starts i->j and G(i,j) starts j->i.
    # After the first edge, the next vertex must be strictly inside (i,j).
    n = len(w)
    col = [1] * n
    best = 1
    for i in range(n - 2, -1, -1):
        row = 1
        for j in range(i + 1, n):
            if blue[w[i]][w[j]]:
                continue
            # col[j] = max G(k,j) for i<k<j; row = max F(i,k) for i<k<j.
            # The sentinel 1 permits stopping after the first edge.
            f, g = 1 + col[j], 1 + row
            if f > row:
                row = f
            if g > col[j]:
                col[j] = g
        best = max(best, row)
    return max(best, max(col))

def expand(p, copies):
    return tuple(x for x in p for _ in range(copies))

hist = {}
minimum = {}
def test(family, w, p, shift=None):
    m = longest(w)
    hist.setdefault(family, Counter())[m] += 1
    if family not in minimum or m < minimum[family][0]:
        minimum[family] = (m, w, p, shift)

reps = 0
for tail in permutations(range(1, 8)):
    p = (0,) + tail
    if p > tuple((-x) % 8 for x in p):
        continue
    reps += 1
    test("four consecutive", expand(p, 4), p)
    first = expand(p, 2)
    for family, q in (("two passes, forward", p), ("two passes, reversed", p[::-1])):
        for s in range(8):
            test(family, first + expand(q[s:] + q[:s], 2), p, s)

assert reps == 2520 and sum(c.total() for c in hist.values()) == 42840
print("permutation representatives:", reps)
for family, counts in hist.items():
    m, w, p, shift = minimum[family]
    print(family, "histogram (path order: words):", dict(sorted(counts.items())))
    print("minimum:", m, "pi:", p, "left shift:", shift, "word:", "".join(map(str, w)))

m, w, _, _ = min(minimum.values())

# Independently recover a longest embedding on the minimizing word.
@cache
def path(i, j):
    assert not blue[w[i]][w[j]]
    lo, hi = sorted((i, j))
    suffix = max((path(j, k) for k in range(lo + 1, hi) if not blue[w[j]][w[k]]),
                 key=len, default=(j,))
    return (i,) + suffix

n = len(w)
witness = max((path(i, j) for i in range(n) for j in range(n)
               if i != j and not blue[w[i]][w[j]]), key=len)
assert len(witness) == m

def verify(vertices):
    ranks = sorted(vertices)
    assert len(set(ranks)) == len(ranks)
    low_first = vertices[0] == ranks[0]
    for t, v in enumerate(vertices):
        assert v == ranks.pop(0 if (t % 2 == 0) == low_first else -1)
    assert all(not blue[w[i]][w[j]] for i, j in zip(vertices, vertices[1:]))

verify(witness)
if m >= 14:
    verify(witness[:14])
degrees = [sum(blue[a][b] for b in w) for a in w]
triangles = sum(blue[w[i]][w[j]] and blue[w[j]][w[k]] and blue[w[i]][w[k]]
                for i, j, k in combinations(range(n), 3))
print("global minimum:", m, "minimizing word:", "".join(map(str, w)))
print("longest red path (zero-based traversal):", witness)
print("blue edges:", sum(degrees)//2, "degree distribution:", dict(Counter(degrees)),
      "blue triangles:", triangles)
```
