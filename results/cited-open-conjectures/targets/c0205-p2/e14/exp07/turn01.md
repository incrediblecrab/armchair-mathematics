```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, prod
from sympy import Matrix

# In a sole-crossing cut (L,S,R) for an internal heavy arc p->q,
# charge each opposite-half vertex in R to p, and each one in L to q.
# Lemma 2.1 makes the charges disjoint at each fixed endpoint.
# For an interface tail, deleting the other three interface tails gives
# R = the whole opposite half. For an interface head, deleting the other
# three heads gives L = the whole opposite half. Thus marked endpoints
# have no capacity left for internal arcs.
word = "AAABB"  # replaced below by the specified run lengths
word = "AA" + "BBB" + "AA" + "BBB" + "AA"
words = (word, word.translate(str.maketrans("AB", "BA")))
for half in "AB":
    profile = Counter()
    for w in words:
        lo = 0
        while lo < len(w):
            hi = lo + 1
            while hi < len(w) and w[hi] == w[lo]:
                hi += 1
            if w[lo] == half:
                v = hi - lo
                marks = len(({lo} if lo else set()) |
                            ({hi - 1} if hi < len(w) else set()))
                profile[v, marks, (v - 1) * 9 <= (v - marks) * 12] += 1
            lo = hi
    print("specified paths, half", half,
          "(component vertices, interface marks, capacity passes):",
          sorted(profile.items()))

for a in (6, 7):
    b = 2 * a
    edges = a + 1
    # Types: marked P, unmarked P, marked Q, unmarked Q.
    total = (4, a - 4, 4, a - 4)

    @lru_cache(None)
    def trees(c, forbid_marked_pair):
        i, j, k, l = c
        left, right = i + j, k + l
        n = left + right
        if n == 1:
            return 1
        if not left or not right:
            return 0
        if not forbid_marked_pair or not i or not k:
            return left ** (right - 1) * right ** (left - 1)
        if not j or not l:
            return 0  # an isolated marked vertex
        lap = [[0] * n for _ in range(n)]
        for x in range(left):
            for y in range(right):
                if x < i and y < k:
                    continue
                z = left + y
                lap[x][x] += 1
                lap[z][z] += 1
                lap[x][z] = lap[z][x] = -1
        return int(Matrix([row[:-1] for row in lap[:-1]]).det(method="bareiss"))

    @lru_cache(None)
    def forests(c, components, mode):
        n = sum(c)
        if not components:
            return int(n == 0)
        if n < components:
            return 0
        root = next(t for t in range(4) if c[t])
        ans = 0
        # Choose the tree containing the first remaining labeled vertex.
        for d in product(*(range(v + 1) for v in c)):
            v = sum(d)
            if not d[root] or n - v < components - 1:
                continue
            marks = d[0] + d[2]
            if mode == 2 and (v - 1) * (b - 3) > (v - marks) * b:
                continue
            ways = trees(d, mode != 0)
            if ways:
                rest = tuple(x - y for x, y in zip(c, d))
                choices = prod(comb(x - (t == root), y - (t == root))
                               for t, (x, y) in enumerate(zip(c, d)))
                ans += choices * ways * forests(rest, components - 1, mode)
        return ans

    counts = [forests(total, b - edges, mode) for mode in range(3)]
    demand, capacity = edges * (b - 3), (b - 8) * b
    print("order", 4 * a, "labeled one-half heavy forests:",
          dict(zip(("all", "no marked-marked edge", "component capacity passes"), counts)))
    print("opposite-half charges required / available:", demand, "/", capacity,
          "; upper bound on critical internal arcs per half:", capacity // (b - 3),
          "of", edges)
    assert counts[0] >= counts[1] > counts[2] == 0 and demand > capacity
```
