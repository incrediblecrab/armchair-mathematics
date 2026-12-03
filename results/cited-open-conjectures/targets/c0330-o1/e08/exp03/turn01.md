```python
from collections import Counter
from itertools import combinations
from math import comb

n, s, k = 21, 5, 6
V = range(n)
ALL = (1 << n) - 1
bit = [1 << v for v in V]
benchmark = comb(s, 2) + s * 16 + (16 - 16 // 10)
assert benchmark == 105

# Orbit bits are ordered lexicographically by (first layer, second layer, distance).
orbits = {}
for u, v in combinations(V, 2):
    d = (v - u) % 7
    key = (u // 7, v // 7, min(d, 7 - d))
    orbits.setdefault(key, []).append((u, v))
keys = sorted(orbits)
edges = [orbits[key] for key in keys]
assert len(keys) == 21 and Counter(map(len, edges)) == {7: 12, 14: 9}
double = sum(1 << i for i, es in enumerate(edges) if len(es) == 14)

# Degree contributions at a representative of each layer.
weights = []
for v in (0, 7, 14):
    contrib = [sum(v in e for e in es) for es in edges]
    assert max(contrib) == 2
    weights.append(tuple(sum(1 << i for i, x in enumerate(contrib) if x == j)
                         for j in (1, 2)))

def path6(A, vertices):
    def extend(options, unused, path):
        while options:
            b = options & -options
            options ^= b
            v = b.bit_length() - 1
            q = path + (v,)
            if len(q) == 6:
                return q
            rest = unused ^ b
            found = extend(A[v] & rest, rest, q)
            if found is not None:
                return found
        return None
    return extend(vertices, vertices, ())

def examine(A):
    # A center needs four other centers and six path vertices as neighbors.
    eligible = sum(bit[v] for v in V if A[v].bit_count() >= 10)
    cliques, best, witness = 0, -1, None

    def visit(candidates, common, centers, need):
        nonlocal cliques, best, witness
        if need == 0:
            cliques += 1
            q = common.bit_count()
            best = max(best, q)
            if q >= 6 and witness is None:
                path = path6(A, common)
                if path is not None:
                    witness = (tuple(v for v in V if centers & bit[v]), path)
            return
        while candidates.bit_count() >= need:
            b = candidates & -candidates
            candidates ^= b
            neighbors = A[b.bit_length() - 1]
            visit(candidates & neighbors, common & neighbors, centers | b, need - 1)

    visit(eligible, ALL, 0, 5)
    return cliques, best, witness

# Control: the extra chord is allowed; removing the middle path edge
# leaves the same five centers and six common neighbors, but no six-vertex path.
control = [0] * n
for u, v in combinations(range(11), 2):
    if u < 5 or v == u + 1 or (u, v) == (5, 7):
        control[u] |= bit[v]
        control[v] |= bit[u]
assert examine(control)[2] is not None
control[7] ^= bit[8]
control[8] ^= bit[7]
assert examine(control) == (1, 6, None)

Dmin = comb(n, 2) - benchmark + 1
Dmax = n * 11 // 2
assert [D for D in range(Dmin, Dmax + 1) if D % 7 == 0] == [112]

at112 = saturated = weighted_repairs = weighted_successes = 0
profiles = Counter()
best_hist = [Counter(), Counter()]
clique_counts = [0, 0]
copy_counts = [0, 0]
first = None

def test(A, kind):
    count, best, witness = examine(A)
    clique_counts[kind] += count
    best_hist[kind][best] += 1
    copy_counts[kind] += int(witness is not None)
    return witness

for mask in range(1 << 21):
    if mask.bit_count() + (mask & double).bit_count() != 16:
        continue
    at112 += 1
    degrees = tuple((mask & one).bit_count() + 2 * (mask & two).bit_count()
                    for one, two in weights)
    if max(degrees) != 11:
        continue
    assert sorted(degrees) == [10, 11, 11]
    profiles[degrees] += 1
    selected = [i for i in range(21) if mask & (1 << i)]
    A = [ALL ^ b for b in bit]
    for i in selected:
        for u, v in edges[i]:
            A[u] ^= bit[v]
            A[v] ^= bit[u]
    assert all(A[v].bit_count() == 20 - degrees[v // 7] for v in V)

    original = test(A, 0)
    repairs = {}
    for i in selected:
        u, v = edges[i][0]
        A[u] ^= bit[v]
        A[v] ^= bit[u]
        witness = test(A, 1)
        if witness is not None:
            repairs[keys[i]] = ((u, v), witness)
            weighted_successes += len(edges[i])
        weighted_repairs += len(edges[i])
        A[u] ^= bit[v]
        A[v] ^= bit[u]
    if original is None and len(repairs) == len(selected):
        saturated += 1
        if first is None:
            first = (mask, [keys[i] for i in selected], repairs)

assert weighted_repairs == 112 * sum(profiles.values())
print("benchmark, masks, masks at D=112:", benchmark, 1 << 21, at112)
print("retained labeled masks by layer degrees:", sorted(profiles.items()))
for i, label in enumerate(("original hosts", "one-edge orbit repairs")):
    print(label, "tested:", sum(best_hist[i].values()), "containing target:", copy_counts[i],
          "eligible five-cliques:", clique_counts[i],
          "max common-neighborhood histogram (-1=no eligible five-clique):", sorted(best_hist[i].items()))
print("individual missing edges represented:", weighted_repairs, "successful:", weighted_successes)
print("saturated masks:", saturated, "first candidate:", first)
```
