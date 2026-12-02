```python
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb

N, r = 33, 7

def triples(n):
    return ((i, j, n-i-j) for i in range(n+1) for j in range(n-i+1))

def arrangements(v):
    return comb(sum(v), v[0]) * comb(v[1] + v[2], v[1])

for balanced in (True, False):
    clique = 0
    high_counts = Counter()
    for total in ([(11, 11, 11)] if balanced else triples(N)):
        if total[0] == 0:
            continue
        mass = arrangements((total[0]-1, total[1], total[2]))  # first letter fixed to 0
        if max(total) >= 14:
            clique += mass
            continue

        accounted = 0
        # Cut immediately after the first label x acquires its seventh occurrence.
        for x in range(3):
            for i, j in product(range(r), repeat=2):
                left = [0, 0, 0]
                left[x], left[(x-1) % 3], left[(x+1) % 3] = r, i, j
                right = [t-a for t, a in zip(total, left)]
                free = left.copy()
                free[0] -= 1  # fixed first letter
                free[x] -= 1  # fixed last letter of the prefix
                if min(right + free) < 0:
                    continue
                count = arrangements(free) * arrangements(right)
                # All these high vertices are blue to all seven low x's.
                high_counts[right[x] + right[(x-1) % 3]] += count
                accounted += count
        assert accounted == mass

    words = clique + sum(high_counts.values())
    assert words == (arrangements((10, 11, 11)) if balanced else 3**32)
    print("balanced" if balanced else "all",
          "words:", words, "certified by single-label clique:", clique,
          "minimum compatible highs otherwise:", min(high_counts),
          "words not certified:", sum(v for h, v in high_counts.items() if h < r))

# Independent interval recursion for the proposed periodic baseline.
w = (0, 1, 2) * 11
def blue(i, j):
    i, j = sorted((i, j))
    return (w[j] - w[i]) % 3 != 1

@cache
def tail(lo, hi, at_high):
    return max(((v,) + (tail(v, hi, False) if at_high else tail(lo, v, True))
                for v in range(lo+1, hi) if blue(hi if at_high else lo, v)),
               key=len, default=())

path = max(((i, j) + tail(i, j, True)
            for i, j in combinations(range(N), 2) if blue(i, j)), key=len)
s = sorted(path)
assert path == tuple(s[t//2] if t % 2 == 0 else s[-1-t//2] for t in range(len(s)))
assert all(blue(i, j) for i, j in zip(path, path[1:]))
print("(012)^11 maximum low-first blue AP:", len(path),
      "traversal (1-based):", tuple(v+1 for v in path))
```
