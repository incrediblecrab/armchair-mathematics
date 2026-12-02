```python
from itertools import permutations, product
from collections import Counter
from functools import lru_cache
from pathlib import Path
import tempfile
import json
import networkx as nx

tree = [(i, i + 1) for i in range(4)] + [(i, i + 5) for i in range(5)]
chords = [(4, 0), (5, 7), (7, 9), (9, 6), (6, 8), (8, 5)]
P = nx.Graph(tree + chords)
autos = [tuple(f[i] for i in range(10))
         for f in nx.isomorphism.GraphMatcher(P, P).isomorphisms_iter()]
assert len(autos) == 120

def symmetric(n):
    ps = list(permutations(range(n)))
    index = {p: i for i, p in enumerate(ps)}
    mul = [[index[tuple(p[j] for j in q)] for q in ps] for p in ps]
    inv = [r.index(0) for r in mul]
    conj = [[mul[mul[g][x]][inv[g]] for x in range(len(ps))] for g in range(len(ps))]
    @lru_cache(None)
    def extend(H, x):
        if x in H:
            return H
        gens = (*H, x)
        seen, todo = {0}, [0]
        while todo:
            a = todo.pop()
            for b in gens:
                c = mul[a][b]
                if c not in seen:
                    seen.add(c)
                    todo.append(c)
        return frozenset(seen)
    def order(t):
        H = frozenset([0])
        for x in t:
            H = extend(H, x)
        return len(H)
    return ps, mul, inv, conj, order

s3, mul, inv, c3, order3 = symmetric(3)
def canon3(t):
    return min(tuple(row[x] for x in t) for row in c3)

gen3 = [t for t in product(range(6), repeat=6) if order3(t) == 6]
unseen = {canon3(t) for t in gen3}
assert (len(gen3), len(unseen)) == (45738, 7623)

def images(t):
    edge = {}
    for (u, v), p in zip(tree + chords, (0,) * 9 + t):
        edge[u, v], edge[v, u] = p, inv[p]
    for f in autos:
        T = [0] * 10
        for u, v in tree:
            T[v] = mul[edge[f[u], f[v]]][T[u]]
        yield canon3(tuple(mul[inv[T[v]]][mul[edge[f[u], f[v]]][T[u]]]
                           for u, v in chords))

orbits = []
while unseen:
    t = min(unseen)
    orb = set(images(t))
    assert t in orb and orb <= unseen and 120 % len(orb) == 0
    unseen -= orb
    orbits.append((t, len(orb)))

s4, _, _, c4, order4 = symmetric(4)
def matching(a, b, c, d):
    return frozenset([frozenset([a, b]), frozenset([c, d])])
M = [matching(0, 1, 2, 3), matching(0, 2, 1, 3), matching(0, 3, 1, 2)]
def quotient(p):
    def image(m):
        return frozenset(frozenset(p[i] for i in e) for e in m)
    return s3.index(tuple(M.index(image(m)) for m in M))
q = [quotient(p) for p in s4]
fibres = [[x for x in range(24) if q[x] == y] for y in range(6)]
assert all(len(f) == 4 for f in fibres)
kernel_rows = [c4[g] for g in fibres[0] if g != 0]

out = Path(tempfile.mkdtemp(prefix="petersen_s4_", dir="."))
weighted = 0
for i, (t, weight) in enumerate(orbits):
    orders = Counter()
    reps = bytearray()
    for a in product(*(fibres[y] for y in t)):
        o = order4(a)
        orders[o] += 1
        if o == 6:
            assert sum(all(p[j] == j for p in map(s4.__getitem__, a)) for j in range(4)) == 1
            continue
        assert o == 24
        if all(a < tuple(row[x] for x in a) for row in kernel_rows):
            reps.extend(a)
    assert orders == {6: 4, 24: 4092} and len(reps) == 6 * 1023
    (out / f"{i}.bin").write_bytes(reps)
    weighted += weight * (len(reps) // 6)

assert sum(w for _, w in orbits) == 7623 and weighted == 7798329
(out / "orbits.json").write_text(json.dumps(orbits))
print("data directory:", out)
print("S3 orbits:", len(orbits), "size histogram:", sorted(Counter(w for _, w in orbits).items()))
print("40-vertex CNFs to test:", 1023 * len(orbits), "weighted total:", weighted)
print("quotient representatives and weights (lexicographic permutation indices):")
print(" ".join("".join(map(str, t)) + ":" + str(w) for t, w in orbits))
```
