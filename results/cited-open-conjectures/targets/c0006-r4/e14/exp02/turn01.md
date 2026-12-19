```python
from collections import Counter
from itertools import combinations, permutations, product

N = 220
D = {1, 4, 7, 10}
blue = [[(a - b) % 11 not in D for b in range(11)] for a in range(11)]
red_pairs = [(a, b) for a, b in combinations(range(11), 2) if not blue[a][b]]
triangles = sum(not (blue[a][b] or blue[a][c] or blue[b][c])
                for a, b, c in combinations(range(11), 3))
print("N, red edges, red triangles:", N, 20**2 * len(red_pairs), 20**3 * triangles)

blocks = {}
for r, direction, width in product(range(3), (1, -1), (1, 4, 20)):
    types = list(range(r, 11, 3))[::direction]
    blocks[r, direction, width] = bytes(t for t in types for _ in range(width)) * (20 // width)

def longest(word):
    # For a blue outer edge i<j, L starts i,j and R starts j,i.
    # L = 1 + max({1} U {R(h,j): i<h<j, hj blue}); R is symmetric.
    col = [1] * len(word)
    best = 1
    for i in range(len(word) - 1, -1, -1):
        row = 1
        allowed = blue[word[i]]
        for j in range(i + 1, len(word)):
            if allowed[word[j]]:
                left_first, right_first = 1 + col[j], 1 + row
                if right_first > col[j]:
                    col[j] = right_first
                if left_first > row:
                    row = left_first
        best = max(best, row)
    return best

hist = Counter()
by_order = {}
options = list(product((1, -1), (1, 4, 20)))
seen = set()
best = N + 1
for order in permutations(range(3)):
    local = Counter()
    for settings in product(options, repeat=3):
        spec = tuple((r, d, w) for r, (d, w) in zip(order, settings))
        word = b"".join(blocks[key] for key in spec)
        assert len(word) == N and word not in seen and all(word.count(t) == 20 for t in range(11))
        seen.add(word)
        score = longest(word)
        local[score] += 1
        hist[score] += 1
        if score < best:
            best, best_spec, best_word = score, spec, word
    by_order[order] = (min(local), local[min(local)], max(local))

assert len(seen) == sum(hist.values()) == 1296
print("longest left-first AP (vertices): frequency", sorted(hist.items()))
print("block order: (minimum, multiplicity of minimum, maximum)", by_order)
print("avoiders:", sum(v for s, v in hist.items() if s < 89))
print("first minimizer (residue, direction, width):", best_spec)

# Independent check on the minimizer: count embeddings by extending a
# traversal inward one vertex at a time, starting only with i -> j for i<j.
# A[i][j] counts paths whose last edge has ordered endpoints i<j.
n = len(best_word)
B = [[blue[x][y] for y in best_word] for x in best_word]
A = [[int(i < j and B[i][j]) for j in range(n)] for i in range(n)]
counts = {2: sum(map(sum, A))}
length = 2
while counts[length]:
    T = [[0] * n for _ in range(n)]
    if length % 2 == 0:  # last vertex j; choose a larger left endpoint
        for j in range(1, n):
            acc = 0
            for i in range(j):
                if B[i][j]:
                    T[i][j] = acc
                    acc += A[i][j]
    else:  # last vertex i; choose a smaller right endpoint
        for i in range(n - 1):
            acc = 0
            for j in range(n - 1, i, -1):
                if B[i][j]:
                    T[i][j] = acc
                    acc += A[i][j]
    A = T
    length += 1
    counts[length] = sum(map(sum, T))
assert length - 1 == best
print("minimizer exact embedding counts:",
      {s: counts.get(s, 0) for s in (89, best, best + 1)})
```
