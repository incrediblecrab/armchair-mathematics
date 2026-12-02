```python
from itertools import combinations, product
from functools import lru_cache
from math import factorial
from collections import Counter
import networkx as nx

E9 = list(combinations(range(9), 2))
shapes = [g for g in nx.graph_atlas_g() if len(g) == 4]
assert len(shapes) == 11
reps = {}
for a, b in product(shapes, repeat=2):
    if b.number_of_edges() != a.number_of_edges() + 2:
        continue
    choices = [list(combinations(range(4), 3 - a.degree(i))) for i in range(4)]
    for rows in product(*choices):
        if any(sum(j in row for row in rows) != 4 - b.degree(j) for j in range(4)):
            continue
        g = nx.Graph()
        g.add_edges_from((0, i + 1) for i in range(4))
        g.add_edges_from((i + 1, j + 1) for i, j in a.edges())
        g.add_edges_from((i + 5, j + 5) for i, j in b.edges())
        g.add_edges_from((i + 1, j + 5) for i, row in enumerate(rows) for j in row)
        assert len(g) == 9 and all(d == 4 for _, d in g.degree()) and nx.is_connected(g)
        key = tuple(sorted(nx.triangles(g).values()))
        bucket = reps.setdefault(key, [])
        if not any(nx.is_isomorphic(g, old) for old in bucket):
            bucket.append(g)

@lru_cache(None)
def labeled_count(degrees):
    if not degrees:
        return 1
    d, *tail = degrees
    total = 0
    for ns in combinations(range(len(tail)), d):
        new = tail.copy()
        for i in ns:
            new[i] -= 1
        if all(0 <= z < len(tail) for z in new):
            total += labeled_count(tuple(sorted(new, reverse=True)))
    return total

bases = sorted((sum(1 << i for i, e in enumerate(E9) if g.has_edge(*e)), g)
               for bucket in reps.values() for g in bucket)
mass = sum(factorial(9) // sum(1 for _ in nx.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
           for _, g in bases)
assert mass == labeled_count((4,) * 9)
print("unlabeled bases:", len(bases), "labeled mass:", mass, flush=True)

def tree_and_chords(word):
    parent = list(range(9))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    tree, chords = [], []
    for t, (i, j) in enumerate(E9):
        if (word >> t) & 1:
            u, v = root(i), root(j)
            if u != v:
                parent[u] = v
                tree.append((i, j))
            else:
                chords.append((i, j))
    assert (len(tree), len(chords)) == (8, 10)
    return tree, chords

def bits(m):
    while m:
        z = m & -m
        yield z.bit_length() - 1
        m ^= z

def pool_orientation(A, B, h):
    # Choose the two-vertex pool first. Its common neighbors in the opposite
    # pool must contain four vertices with two disjoint complement edges.
    for u, v in combinations(bits(A), 2):
        if (h[u] >> v) & 1:
            continue
        C = B & h[u] & h[v]
        if C.bit_count() < 4:
            continue
        for p, q in combinations(bits(C), 2):
            if (h[p] >> q) & 1:
                continue
            R = C ^ (1 << p) ^ (1 << q)
            if any(R & ~((1 << w) | h[w]) for w in bits(R)):
                return True
    return False

def classify(h):
    separate = []
    for i, j in E9:
        x = 2 * i
        A = h[x]
        for y in (2*j, 2*j + 1):
            B = h[y]
            if ((A >> y) & 1) or (A & B):
                continue
            if not any(h[u] & B for u in bits(A)):
                return "diameter_fail"
            separate.append((A, B))
    for A, B in separate:
        if not (pool_orientation(A, B, h) or pool_orientation(B, A, h)):
            return "pool_fail"
    return "survive"

total = Counter()
print("base word (hex), diameter_fail, pool_fail_after_diameter, survive", flush=True)
for word, _ in bases:
    tree, chords = tree_and_chords(word)
    tally = Counter()
    for s in range(1024):
        h = [1 << (x ^ 1) for x in range(18)]
        for t, (i, j) in enumerate(chords + tree):
            sign = (s >> t) & 1
            for b in (0, 1):
                u, v = 2*i + b, 2*j + (b ^ sign)
                h[u] |= 1 << v
                h[v] |= 1 << u
        tally[classify(h)] += 1
    total.update(tally)
    print(f"{word:09x}", *(tally[k] for k in ("diameter_fail", "pool_fail", "survive")), flush=True)
print("total:", dict(total))
```
