```python
from collections import Counter
from itertools import combinations, combinations_with_replacement

B = [1 << i for i in range(16)]
sigma = (1, 0, 3, 2, 9, 8, 7, 6, 5, 4)
R_pairs = ((10, 11), (12, 13), (14, 15))

def vertices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def add(g, i, j):
    g[i] |= B[j]
    g[j] |= B[i]

def cliques4(g, mask):
    for i, j, k, l in combinations(vertices(mask), 4):
        if (g[i] & B[j] and g[i] & g[j] & B[k]
                and g[i] & g[j] & g[k] & B[l]):
            yield i, j, k, l

def path6(g, unused, path=()):
    if len(path) == 6:
        return path
    choices = unused if not path else unused & g[path[-1]]
    for v in vertices(choices):
        p = path6(g, unused ^ B[v], path + (v,))
        if p is not None:
            return p

def witness(g):
    # A center needs three other centers and six distinct path neighbors.
    eligible = sum(B[v] for v in range(16) if g[v].bit_count() >= 9)
    for i, j, k, l in cliques4(g, eligible):
        common = g[i] & g[j] & g[k] & g[l]
        if common.bit_count() >= 6:
            p = path6(g, common)
            if p is not None:
                return (i, j, k, l), p

def repair(g, edge):
    h = g.copy()
    add(h, *edge)
    return witness(h)

# Swapping the two members of an omitted pair exchanges S and sigma(S).
options = []
for S in combinations(range(10), 3):
    a = sum(B[i] for i in S)
    b = sum(B[sigma[i]] for i in S)
    if a < b and (a & b).bit_count() >= 2:
        options.append((a, b))
assert len(options) == 20

for marked in ((0, 1), (6, 7)):
    base = [0] * 16
    for i, j in combinations(range(10), 2):
        if (i < 4 or j == i + 1) and (i, j) != marked:
            add(base, i, j)
    for i, j in combinations(range(10, 16), 2):
        if (i, j) not in R_pairs:
            add(base, i, j)
    assert witness(base) is None and repair(base, marked) is not None

    hist = Counter()
    survivors = saturated = 0
    for triple in combinations_with_replacement(range(20), 3):
        # Restore the labels of the three pairs and both orientations per pair.
        weight = 8 * {1: 1, 2: 3, 3: 6}[len(set(triple))]
        g = base.copy()
        for pair, opt in zip(R_pairs, triple):
            for x, neighbors in zip(pair, options[opt]):
                for y in vertices(neighbors):
                    add(g, x, y)
        assert sum(a.bit_count() for a in g) == 128
        minimum_is_7 = min(a.bit_count() for a in g) == 7
        free = witness(g) is None
        clique_tests = sum(next(cliques4(g, g[x] & g[y]), None) is not None
                           for x, y in R_pairs)
        repairs = sum(repair(g, e) is not None for e in R_pairs) if free else -1
        hist[minimum_is_7, free, clique_tests, repairs] += weight
        if free and repairs == 3:
            survivors += weight
            missing = [e for e in combinations(range(16), 2)
                       if not g[e[0]] & B[e[1]]]
            assert len(missing) == 56
            cert = [(e, repair(g, e)) for e in missing]
            if all(w is not None for _, w in cert):
                saturated += weight
                print("COUNTEREXAMPLE:", marked, [options[t] for t in triple], cert)

    assert sum(hist.values()) == 40**3
    print("marked:", marked, "labeled configurations:", sum(hist.values()))
    print("(minimum_degree_7, target_free, R_pairs_with_common_K4, actual_R_repairs): count")
    for key, count in sorted(hist.items()):
        print(key, count)
    print("survived all three R repairs:", survivors, "saturated:", saturated)
```
