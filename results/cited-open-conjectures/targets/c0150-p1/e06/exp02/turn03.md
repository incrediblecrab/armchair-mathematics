```python
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb
import networkx as nx

# Independent integer test: find the least weight cutoff that distinguishes
# every tested tree of each order, not just the profile-matched seeds.
M = 96
words = ["A", "B"]
for _ in range(4):
    words = sorted(a+b for a, b in combinations_with_replacement(words, 2))
words = [w for w in words if w.count("A") == 8]
U, V = "AABB", "ABAB"
seed = (U+U+V+V, U+V+U+V)

def rooted(g, v, parent=None):
    return tuple(sorted(rooted(g, u, v) for u in g[v] if u != parent))

def label(t):
    return "(" + "".join(map(label, t)) + ")"

for m in (3, 4, 5):
    n = 16*m + 15
    types = sorted({rooted(g, v) for g in nx.nonisomorphic_trees(m) for v in g})
    # Every digit counts colorings of at most n vertices with weight <= M.
    # Even unrestricted assignments are bounded by this weak-composition count.
    bits = 8 * ((comb(M+n-1, n-1).bit_length()+7)//8)
    digit = (1 << bits) - 1
    masks = [(1 << ((M-i+1)*bits)) - 1 for i in range(M+1)]

    @cache
    def series(t):
        # Rows indexed by root color i; retain weight at most M-i before
        # inserting the root. Colors > M cannot contribute.
        row = [1] * (M+1)
        for child in t:
            _, allowed = series(child)
            row = [(x*(y & mask)) & mask
                   for x, y, mask in zip(row, allowed, masks)]
        fixed = [x << (bits*i) for i, x in enumerate(row)]
        total = sum(fixed)
        return total, tuple(total-x for x in fixed)

    def first(x, y):
        d = x ^ y
        return ((d & -d).bit_length()-1)//bits if d else M+1

    def coeff(x, k):
        return (x >> (bits*k)) & digit

    all_rows = []
    seed_hist = Counter()
    latest_seed = None
    for a, b in combinations(types, 2):
        @cache
        def tree(w):
            if len(w) == 1:
                return a if w == "A" else b
            h = len(w)//2
            return tuple(sorted((tree(w[:h]), tree(w[h:]))))

        values = {w: series(tree(w))[0] for w in words}
        for w, x in values.items():
            all_rows.append((x, (label(a), label(b), w)))
        x, y = (values[w] for w in seed)
        k = first(x, y)
        seed_hist[k] += 1
        if k <= M:
            assert coeff(x, k) > coeff(y, k)
            record = (k, label(a), label(b), coeff(x, k), coeff(y, k))
            if latest_seed is None or k > latest_seed[0]:
                latest_seed = record
        tree.cache_clear()
        series.cache_clear()

    print("order", n, "trees", len(all_rows), "distinct integer prefixes through",
          M, len({x for x, _ in all_rows}))
    print("seed first unequal weight -> gadget-pair count:", sorted(seed_hist.items()),
          "(a weight of M+1 denotes unresolved)")
    print("latest resolved seed (weight, A, B, UUVV count, UVUV count):", latest_seed)

    # Least-significant bytes encode the lowest weights. In this lexicographic
    # order a pair with the longest equal coefficient prefix occurs adjacently.
    all_rows.sort(key=lambda t: t[0].to_bytes((M+1)*bits//8, "little"))
    k, left, right = max(
        ((first(x[0], y[0]), x, y) for x, y in zip(all_rows, all_rows[1:])),
        key=lambda item: item[0])
    if k <= M:
        print("least cutoff separating the whole order:", k,
              "last pair (A,B,word):", left[1], right[1],
              "counts:", coeff(left[0], k), coeff(right[0], k))
    else:
        print("An unresolved prefix pair:", left[1], right[1])
```
