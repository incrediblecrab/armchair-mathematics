```python
from collections import Counter
from itertools import combinations
from math import comb

def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])

def test(a, c):
    d = a + c
    D = {(0, j) for j in range(a)} | {(1, j) for j in range(c)}
    X = sorted({sub(u, v) for u in D for v in D})
    T = sorted({sub(x, u) for x in X for u in D})
    bit = {t: 1 << k for k, t in enumerate(T)}
    point = {x: sum(bit[sub(x, u)] for u in D) for x in X}
    anchor = point[0, 0]

    # D uses each color exactly once, and translating adds a constant color.
    color = {x: (a * x[0] + x[1]) % d for x in X}
    for t in T:
        colors = [color[x] for x in X if point[x] & bit[t]]
        assert len(colors) == len(set(colors))

    used = {}
    eligible = Counter()
    canonical = Counter()
    distinct_masks = set()
    for r in (1, 2, 3):
        for H in combinations(X, r):
            m = point[H[0]]
            for x in H[1:]:
                m &= point[x]
            if not (m & anchor):
                continue
            eligible[r] += 1
            distinct_masks.add(m)
            key = tuple(sorted(color[x] for x in H))
            # Distinct holes with this key have disjoint full witness masks:
            # a pairwise-compatible selection can take at most one.
            assert not (used.get(key, 0) & m)
            used[key] = used.get(key, 0) | m
            if all(x in D for x in H):
                assert m & bit[0, 0]
                canonical[r] += 1

    upper = Counter(map(len, used))
    assert upper == canonical == {r: comb(d, r) for r in (1, 2, 3)}
    optimum = 1 + sum(canonical.values())
    if (a, c) == (4, 5):
        print("(4,5): |X|, |T| =", len(X), len(T),
              "; eligible holes by rank =", [eligible[r] for r in (1, 2, 3)],
              "; distinct eligible masks =", len(distinct_masks),
              "; optimal counts incl. empty =", [1, *[canonical[r] for r in (1, 2, 3)]])
    return optimum

for d in range(5, 12):
    values = [test(a, d - a) for a in range(2, d - 1)]
    assert len(set(values)) == 1
    print("d =", d, "ordered shapes =", len(values), "exact maximum =", values[0],
          "target =", 2**d, "surplus =", values[0] - 2**d)
```
