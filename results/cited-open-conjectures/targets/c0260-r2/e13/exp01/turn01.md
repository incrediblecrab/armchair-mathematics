```python
from collections import Counter
from itertools import combinations, product
import networkx as nx

def edge(u, v):
    return tuple(sorted((u, v)))

C = [edge(j, (j + 1) % 10) for j in range(10)]
K5 = set(combinations(range(5), 2))
word = tuple(map(int, "5125431432"))

# Enumerate M independently of the proposed bit encoding.
def matchings(V):
    if not V:
        yield ()
        return
    u, *rest = V
    for v in rest:
        if edge(u, v) not in C:
            for tail in matchings([w for w in rest if w != v]):
                yield (edge(u, v),) + tail

def lift(t):
    return frozenset(edge(2*i + t[i], 2*j + 1 - t[j])
                     for i in range(5) for j in [(i+2) % 5])

bits = {lift(t): t for t in product(range(2), repeat=5)}
assert len(bits) == 32
seen = set()
branches, swapped_sizes = Counter(), Counter()
certificates = []

for M in matchings(list(range(10))):
    E = C + list(M)
    L = nx.Graph()
    L.add_nodes_from(range(15))
    L.add_edges_from((i, j) for i, j in combinations(range(15), 2)
                     if set(E[i]).intersection(E[j]))
    d = dict(nx.all_pairs_shortest_path_length(L))

    Q = []
    for p in (0, 1):
        owner = {v: i for i in range(5) for v in C[p + 2*i]}
        quotient = Counter(edge(owner[u], owner[v]) for u, v in E
                           if owner[u] != owner[v])
        conflicts = {(i, j) for i, j in K5 if d[p+2*i][p+2*j] <= 2}
        assert set(quotient) == conflicts
        Q.append(quotient)

    exceptional = set(Q[0]) == K5
    assert exceptional == (frozenset(M) in bits), M
    p, r = 0, None
    if not exceptional:
        branch = "first alternating matching works"
    else:
        seen.add(frozenset(M))
        t = bits[frozenset(M)]
        double = [i for i in range(5) if t[i] == t[(i+2) % 5] == 1]
        swapped_sizes[(bool(double), len(Q[1]))] += 1
        if double:
            for i in double:
                assert edge(2*i+1, 2*((i+2) % 5)) in M
                assert Q[1][edge(i, (i+1) % 5)] >= 2
            assert set(Q[1]) != K5
            p = 1
            branch = "swap by diagonal 11"
        else:
            r = next(k for k in range(5) if all(
                not t[i] or (i-k) % 5 in (0, 1) for i in range(5)))
            branch = "rotated explicit word"

    if r is None:
        # A noncomplete graph on five vertices: reuse color 2 on a nonedge.
        u, v = min(K5 - set(Q[p]))
        strong = {u: 2, v: 2}
        strong.update(zip(sorted(set(range(5)) - {u, v}), (3, 4, 5)))
        colors = [1]*10 + [0]*5
        for i in range(5):
            colors[p+2*i] = strong[i]
    else:
        colors = [word[(j-2*r) % 10] for j in range(10)] + [0]*5

    minima = tuple(min((d[i][j] for i, j in combinations(range(15), 2)
                        if colors[i] == colors[j] == c), default=float("inf"))
                   for c in range(6))
    assert colors[10:] == [0]*5
    assert all(x >= bound for x, bound in zip(minima, (2,2,3,3,3,3))), (
        M, branch, colors, minima)
    branches[branch] += 1
    if exceptional and r == 0:
        certificates.append(("".join(map(str, t)), M, minima))

assert seen == set(bits)
assert len(certificates) == 4
print("Labeled chord matchings on fixed C10:", sum(branches.values()))
print("Verified full colorings by branch:", dict(branches))
print("Exceptional lifts:", len(seen))
print("(has diagonal 11, swapped quotient edge count):", sorted(swapped_sizes.items()))
print("Unrotated word certificates: bits, M, exact class minima in order 0..5")
for row in sorted(certificates):
    print(*row)
```
