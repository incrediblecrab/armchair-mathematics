```python
from collections import Counter
from functools import cache
from itertools import combinations, permutations

N = 80
Q = (1, 2, 5, 10)
blue = tuple(tuple((a - b) % 8 not in (1, 4, 7) for b in range(8))
             for a in range(8))

def word(p, q):
    return sum((([a] * q + [b] * q) * (10 // q)
                for a, b in zip(p[::2], p[1::2])), [])

def longest(w):
    # At (i,j), col[j] is the best right-starting continuation from j
    # inside (i,j]; row is the best left-starting one from i inside [i,j).
    col = [1] * len(w)
    best = 1
    for i in range(len(w) - 2, -1, -1):
        row = 1
        allowed = blue[w[i]]
        for j in range(i + 1, len(w)):
            if allowed[w[j]]:
                left, right = 1 + col[j], 1 + row
                if left > best:
                    best = left
                if left > row:
                    row = left
                if right > col[j]:
                    col[j] = right
    return best

hist = {q: Counter() for q in Q}
first = {}
for tail in permutations(range(1, 8)):
    if tail > tuple((-a) % 8 for a in tail):
        continue
    p = (0,) + tail
    for q in Q:
        length = longest(word(p, q))
        hist[q][length] += 1
        first.setdefault((q, length), p)

for q in Q:
    h = hist[q]
    assert sum(h.values()) == 2520
    m = min(h)
    print("q", q, "minimum", m, "attainers", h[m], "first", first[q, m],
          "maximum", max(h), "at_most_32", sum(v for k, v in h.items() if k <= 32))
assert min(hist[10]) >= 40

m, q = min((min(hist[q]), q) for q in Q)
p = first[q, m]
w = word(p, q)
assert len(w) == N and all(w.count(a) == 10 for a in range(8))
B = [[blue[a][b] for b in w] for a in w]
print("global minimum", m, "q", q, "permutation", p)
print("red edges", sum(not B[i][j] for i, j in combinations(range(N), 2)))
triangles = sum(not (B[i][j] or B[j][k] or B[i][k])
                for i, j, k in combinations(range(N), 3))
print("red MC3", triangles)
assert triangles == 0

# Independent exact count: cut immediately after the largest selected low
# vertex s. Low vertices increase and high vertices decrease in traversal
# order. Keeping only paths with final low vertex s counts each copy once.
def count_ap(k):
    total = 0
    for s in range((k + 1) // 2 - 1, N - k // 2):
        width = N - s - 1
        adj = [r[s + 1:] for r in B[:s + 1]]
        dp = [r.copy() for r in adj]  # first low -> first high
        for step in range(3, k + 1):
            if step % 2:
                sums = [0] * width
                for i, r in enumerate(dp):
                    for j, old in enumerate(r):
                        r[j] = sums[j] if adj[i][j] else 0
                        sums[j] += old
            else:
                for i, r in enumerate(dp):
                    acc = 0
                    for j in range(width - 1, -1, -1):
                        old = r[j]
                        r[j] = acc if adj[i][j] else 0
                        acc += old
        total += sum(dp[s])
    return total

counts = {k: count_ap(k) for k in sorted({33, m, m + 1})}
print("blue AP counts for minimizer", counts)
assert counts[m] > 0 and counts[m + 1] == 0
assert (counts[33] == 0) == (m < 33)

@cache
def trace(i, j, left):
    if left:
        return (i,) + max((trace(t, j, False) for t in range(i + 1, j) if B[t][j]),
                          key=len, default=(j,))
    return (j,) + max((trace(i, t, True) for t in range(i + 1, j) if B[i][t]),
                      key=len, default=(i,))

path = max((trace(i, j, True) for i, j in combinations(range(N), 2) if B[i][j]),
           key=len)
v = sorted(path)
assert len(path) == len(set(path)) == m
assert all(x == (v[t // 2] if t % 2 == 0 else v[-1 - t // 2])
           for t, x in enumerate(path))
assert all(B[a][b] for a, b in zip(path, path[1:]))
print("longest blue AP, 1-based vertices in traversal order:", tuple(x + 1 for x in path))
```
