```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb

bits22 = "000000011111111111011001111111111111110000001111111111111001111111111111111000000011111111111110000011111111111000101111111111001011111111110000111111111000101111111000000111110101111111000111111000001110001111000111001100110100000"
hex24 = "009ffe0dff487ffa402ffcfff489bffffe9007f1afe01fb5fe5fc0b02c3d167cb0000"
bits24 = "".join(f"{int(c, 16):04b}" for c in hex24)

def decode(n, bits):
    assert len(bits) == comb(n, 2) and set(bits) == {"0", "1"}
    blue = [[True] * n for _ in range(n)]  # Diagonal: distinct clones are blue.
    for (i, j), bit in zip(combinations(range(n), 2), bits, strict=True):
        blue[i][j] = blue[j][i] = (bit == "0")
    return blue

def longest(blue, labels):
    n = len(labels)
    right = [1] * n
    best = 1
    for i in reversed(range(n)):
        left = 1
        row = blue[labels[i]]
        for j in range(i + 1, n):
            # Before updating: left = L(i,j-1), right[j] = R(i+1,j).
            if row[labels[j]]:
                left, right[j] = max(left, 1 + right[j]), max(right[j], 1 + left)
        best = max(best, left)  # Only L(i,n-1), never R.
    return best

def tuple_counts(blue, labels, k, ell):
    n = len(labels)
    graph = [[blue[a][b] for b in labels] for a in labels]
    cycle = [(a, (a + 1) % k) for a in range(k)]
    zig = [a // 2 if a % 2 == 0 else ell - 1 - a // 2 for a in range(ell)]
    path = list(zip(zig, zig[1:]))
    red = sum(all(not graph[t[a]][t[b]] for a, b in cycle)
              for t in combinations(range(n), k))
    count, first = 0, None
    for t in combinations(range(n), ell):
        if all(graph[t[a]][t[b]] for a, b in path):
            count += 1
            if first is None:
                first = tuple(t[a] + 1 for a in zig)
    return red, count, first

for n, extra, k, ell, bits in [(22, 5, 5, 7, bits22), (24, 4, 4, 9, bits24)]:
    blue = decode(n, bits)
    base = tuple_counts(blue, range(n), k, ell - 1)
    print("base", n, "red MC, blue AP:", base[:2], flush=True)
    assert base[:2] == (0, 0)
    N = n + extra
    assert N == ((2 * k - 1) * (ell - 1) + 1) // 2
    hist = Counter()
    best = N + 1
    for added in combinations_with_replacement(range(n), extra):
        sizes = [1] * n
        for i in added:
            sizes[i] += 1
        labels = [i for i, size in enumerate(sizes) for _ in range(size)]
        score = longest(blue, labels)
        hist[score] += 1
        if score < best:
            best, best_sizes, best_labels = score, sizes, labels
    assert hist.total() == comb(N - 1, extra)
    red, paths, first = tuple_counts(blue, best_labels, k, ell)
    assert red == 0 and (paths == 0) == (best < ell)
    print("k,ell,N:", (k, ell, N), "distributions:", hist.total(),
          "longest-blue-AP histogram:", sorted(hist.items()))
    print("minimum:", best, "minimizers:", hist[best],
          "avoiding lifts:", sum(c for s, c in hist.items() if s < ell))
    print("first minimizing multiplicity vector (base vertex order):", best_sizes)
    print("red MC:", red, "of", comb(N, k), "blue AP:", paths, "of", comb(N, ell),
          "first blue AP in traversal order (1-based):", first, flush=True)
```
