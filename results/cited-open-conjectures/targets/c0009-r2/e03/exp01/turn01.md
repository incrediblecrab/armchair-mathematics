```python
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, pairwise
from math import comb

mask = 0x6b4d1e1a1f07f2fd4fd07fa12fffff825ff92ffc7ff00
seed_red = [[True] * 20 for _ in range(20)]  # diagonal: distinct copies in one clique
for bit, (i, j) in enumerate(combinations(range(20), 2)):
    seed_red[i][j] = seed_red[j][i] = not ((mask >> bit) & 1)
assert mask.bit_length() <= comb(20, 2) and mask.bit_count() == 111

def labels(extras):
    sizes = [1] * 20
    for i in extras:
        sizes[i] += 1
    return [i for i, size in enumerate(sizes) for _ in range(size)]

def longest(word, witness=False):
    n = len(word)
    # D[i][j]: maximum order starting i -> j; 1 is the nonedge sentinel.
    D = [[1] * n for _ in range(n)]
    best = 1
    for gap in range(1, n):
        for i in range(n - gap):
            j = i + gap
            if seed_red[word[i]][word[j]]:
                D[i][j] = 1 + max(D[j][i+1:j], default=1)
                D[j][i] = 1 + max(D[i][i+1:j], default=1)
                best = max(best, D[i][j], D[j][i])
    if not witness:
        return best
    i, j = next((i, j) for i in range(n) for j in range(n) if D[i][j] == best)
    path = [i, j]
    while D[i][j] > 2:
        k = next(k for k in range(min(i,j)+1, max(i,j)) if D[j][k] == D[i][j]-1)
        path.append(k)
        i, j = j, k
    return best, path

def direct_check(word, order):
    # Independent mask indexing and literal checks in both paper rank orders.
    n = len(word)
    red = [[False] * n for _ in range(n)]
    for i, j in combinations(range(n), 2):
        u, v = word[i], word[j]
        red[i][j] = red[j][i] = (u == v or not ((mask >> (u*(39-u)//2 + v-u-1)) & 1))
    ranks = tuple(t//2 if t % 2 == 0 else order-1-t//2 for t in range(order))
    patterns = [tuple(pairwise(ranks)), tuple(pairwise(order-1-r for r in ranks))]
    hits = [0, 0]
    for s in combinations(range(n), order):
        for h, edges in enumerate(patterns):
            if all(red[s[u]][s[v]] for u, v in edges):
                hits[h] += 1
    blue = sum(not (red[i][j] or red[j][k] or red[k][l] or red[i][l])
               for i,j,k,l in combinations(range(n), 4))
    return hits, blue

print("seed: longest and witness; red P7 counts and blue C4 count:",
      longest(labels(()), True), direct_check(labels(()), 7))

hist = Counter()
by_shape = defaultdict(Counter)
minimum = 25
for extra in combinations_with_replacement(range(20), 4):
    length = longest(labels(extra))
    hist[length] += 1
    shape = tuple(sorted(Counter(extra).values(), reverse=True))
    by_shape[shape][length] += 1
    if length < minimum:
        minimum, first = length, extra

assert sum(hist.values()) == comb(23, 4) == 8855
print("longest red order -> number of inflations:", sorted(hist.items()))
for shape in sorted(by_shape):
    print("extra multiplicities", shape, "->", sorted(by_shape[shape].items()))

word = labels(first)
print("minimum:", minimum, "first minimizing extra multiset:", first)
print("extra vector:", tuple(first.count(i) for i in range(20)))
print("longest red traversal (K24 vertex numbers):", longest(word, True)[1])
hits, blue = direct_check(word, 8)
print("independent minimizer check:", comb(24,8), "eight-subsets, red counts", hits,
      ";", comb(24,4), "four-subsets, blue count", blue)
assert blue == 0 and ((sum(hits) == 0) == (minimum < 8))
```
