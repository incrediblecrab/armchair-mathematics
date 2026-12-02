```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb
import networkx as nx

@cache
def canonical_word(w):
    if len(w) == 1:
        return w
    k = len(w) // 2
    return "".join(sorted((canonical_word(w[:k]), canonical_word(w[k:]))))

words = ["A", "B"]
for _ in range(4):
    words = sorted(a + b for a, b in combinations_with_replacement(words, 2))
words = [w for w in words if w.count("A") == 8]
assert set(words) == {
    canonical_word("".join("A" if i in s else "B" for i in range(16)))
    for s in combinations(range(16), 8)
}

def profile(w, k):
    counts = Counter()
    for slots in combinations(range(16), k):
        marked = ["."] * 16
        for i in slots:
            marked[i] = w[i]
        counts[canonical_word("".join(marked))] += 1
    assert sum(counts.values()) == comb(16, k)
    return tuple(sorted(counts.items()))

U, V = "AABB", "ABAB"
seed = tuple(map(canonical_word, (U + U + V + V, U + V + U + V)))
profiles = {w: tuple(profile(w, k) for k in (1, 2, 3)) for w in words}
assert seed[0] != seed[1] and profiles[seed[0]] == profiles[seed[1]]
four_mark = canonical_word("AA......AA......")
print("Seed:", seed)
print("Matched nonempty typed orbit bins at k=1,2,3:",
      [len(row) for row in profiles[seed[0]]])
print("Four A's, a sibling pair in each opposite half:",
      [dict(profile(w, 4)).get(four_mark, 0) for w in seed])

buckets = defaultdict(list)
for w in words:
    buckets[profiles[w]].append(w)
matched = [pair for bucket in buckets.values() for pair in combinations(bucket, 2)]
print("Balanced arrangement orbits:", len(words), "profile classes:", len(buckets),
      "class size histogram:", sorted(Counter(map(len, buckets.values())).items()))
print("All distinct arrangement pairs with matching profiles:", matched)

def rooted_code(g, v, parent=None):
    return tuple(sorted(rooted_code(g, u, v) for u in g[v] if u != parent))

@cache
def size(t):
    return 1 + sum(map(size, t))

@cache
def graft(w, a, b):
    if len(w) == 1:
        return a if w == "A" else b
    k = len(w) // 2
    return tuple(sorted((graft(w[:k], a, b), graft(w[k:], a, b))))

gadgets = {}
for m in (3, 4, 5):
    gadgets[m] = sorted({rooted_code(g, v) for g in nx.nonisomorphic_trees(m)
                         for v in g})
    assert len(gadgets[m]) == {3: 2, 4: 4, 5: 9}[m]
    for a, b in combinations(gadgets[m], 2):
        t, u = (graft(w, a, b) for w in seed)
        # Both child components have (n-1)/2 vertices, so the top is the
        # unique centroid. Its rooted code is therefore an unrooted code.
        for tree in (t, u):
            assert size(tree) == 16*m + 15
            assert all(2*size(child) == size(tree)-1 for child in tree)
        assert t != u
    print("Distinct seed unrooted codes verified: order", 16*m+15,
          "gadget pairs", comb(len(gadgets[m]), 2))

p, q = 2**127 - 1, 2
moment = [None] + [pow(1 - pow(q, k, p), -1, p) for k in range(1, 96)]

def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return [v % p for v in out]

@cache
def H(t):
    # With root color i fixed, P(q^i) is its contribution, P=z*prod H_child.
    # H=F-P excludes the external parent's color, and F=L(P).
    prod = [1]
    for child in t:
        prod = multiply(prod, H(child))
    F = sum(c * moment[k] for k, c in enumerate(prod, 1)) % p
    return (F,) + tuple(-c % p for c in prod)

for m, types in gadgets.items():
    assert len({H(t) for t in types}) == len(types)
    all_values = defaultdict(list)
    product = seed_product = 1
    comparisons = 0
    for a, b in combinations(types, 2):
        vals = {w: H(graft(w, a, b))[0] for w in words}
        for w, value in vals.items():
            all_values[value].append((a, b, w))
        for w, v in matched:
            product = product * (vals[w] - vals[v])**2 % p
            comparisons += 1
        x, y = (vals[w] for w in seed)
        seed_product = seed_product * (x-y)**2 % p
        if m == 3:
            print("63-vertex seed (A,B rooted child tuples):", (a, b),
                  "F residues in UUVV,UVUV order:", (x, y))
    ties = [group for group in all_values.values() if len(group) > 1]
    print("Order", 16*m+15, "trees:", len(words)*comb(len(types), 2),
          "distinct full F residues:", len(all_values),
          "profile-matched comparisons:", comparisons,
          "squared difference products mod 2^127-1 (matched, seed):",
          (product, seed_product), "residue ties:", ties)
```
