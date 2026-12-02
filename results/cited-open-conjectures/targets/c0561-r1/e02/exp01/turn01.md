```python
from itertools import combinations, permutations
from collections import Counter
from math import comb, factorial, prod

n = 11
bits = [1 << i for i in range(n)]
def layer(k):
    return [sum(c) for c in combinations(bits, k)]
def points(a):
    return tuple(i + 1 for i in range(n) if a & bits[i])

triples, fives = layer(3), layer(5)
universe = layer(4) + layer(6)
maps = {}
for k in range(5):
    maps[k] = [tuple(sum(1 << p[i] for i in range(k) if m >> i & 1)
                     for m in range(1 << k)) for p in permutations(range(k))]

# Vertex incidence signatures classify an edge-ordered system up to vertex
# relabeling. Minimize over edge orders to classify the unordered system.
def signatures(H):
    return tuple(sorted(sum(1 << j for j, e in enumerate(H) if e & b)
                        for b in bits))
def key(H):
    s = signatures(H)
    return min(tuple(sorted(p[x] for x in s)) for p in maps[len(H)])
def orbit_size(H):
    s = signatures(H)
    edge_aut = sum(tuple(sorted(p[x] for x in s)) == s for p in maps[len(H)])
    return factorial(n) // (edge_aut * prod(factorial(c) for c in Counter(s).values()))

levels = [[()]]
for k in range(1, 5):
    reps = {}
    for H in levels[-1]:
        for e in triples:
            if e not in H:
                G = H + (e,)
                reps.setdefault(key(G), G)
    levels.append(list(reps.values()))
for k, reps in enumerate(levels):
    total = sum(map(orbit_size, reps))
    assert total == comb(len(triples), k)
    print("triples / isomorphism types / labeled systems:", k, len(reps), total)

# Each trace class is a bitset of members of the two-rank universe.
rows = []
for S in fives:
    groups = {}
    for j, A in enumerate(universe):
        T = A & S
        groups[T] = groups.get(T, 0) | (1 << j)
    assert len(groups) == 32
    rows.append(sorted(groups.items()))

target = comb(n, 4) + 1
tally, labeled, passed = Counter(), Counter(), Counter()
for reps in levels:
    for H in reps:
        F = sum(1 << j for j, A in enumerate(universe)
                if (A.bit_count() == 4) == any(A & e == e for e in H))
        size = F.bit_count()
        if not target <= size <= target + 4:
            continue
        tally[size] += 1
        labeled[size] += orbit_size(H)
        nodes = Counter()
        root_info = []
        leaf_margins = Counter()

        def search(G, depth):
            budget = G.bit_count() - target
            nodes[depth] += 1
            shattered = 0
            best = None
            for i, row in enumerate(rows):
                counts = [(G & C).bit_count() for T, C in row]
                m = min(counts)
                if not m:
                    continue
                shattered += 1
                choices = [j for j, c in enumerate(counts) if c <= budget]
                score = (len(choices), -m, i)
                if best is None or score < best[0]:
                    best = (score, i, m, choices)
            if best is None:
                return G
            _, i, m, choices = best
            if depth == 0:
                root_info.extend([shattered, points(fives[i]), m,
                                  [(points(rows[i][j][0]), (G & rows[i][j][1]).bit_count())
                                   for j in choices]])
            if not choices:
                leaf_margins[budget, m] += 1
            for j in choices:
                child = G & ~rows[i][j][1]
                assert target <= child.bit_count() < G.bit_count()
                answer = search(child, depth + 1)
                if answer is not None:
                    return answer
            return None

        answer = search(F, 0)
        print("H", tuple(map(points, H)), "ranks",
              ((F & ((1 << comb(n, 4)) - 1)).bit_count(),
               (F >> comb(n, 4)).bit_count()),
              "root [#shattered, S, min multiplicity, affordable (T,c)]", root_info,
              "nodes by depth", sorted(nodes.items()),
              "dead leaves ((budget,min multiplicity),count)", sorted(leaf_margins.items()))
        if answer is not None:
            passed[size] += 1
            members = [A for j, A in enumerate(universe) if answer >> j & 1]
            assert len(members) >= target
            assert not any(A != B and A & B == A for A in members for B in members)
            alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUV"
            cert = []
            for S in fives:
                coords = [b for b in bits if b & S]
                traces = {A & S for A in members}
                cert.append(next(alphabet[t] for t in range(32)
                                 if sum(b for j, b in enumerate(coords) if t >> j & 1)
                                 not in traces))
            dim = max(k for k in range(5) if any(
                len({A & S for A in members}) == 1 << k for S in layer(k)))
            print("COUNTEREXAMPLE size / VCdim / deletions:", len(members), dim,
                  [points(A) for j, A in enumerate(universe) if (F ^ answer) >> j & 1])
            print("Missing traces, lexicographic five-sets, low bit = smallest point:",
                  "".join(cert))

print("size / retained types / labeled systems / types with a survivor")
for size in range(target, target + 5):
    print(size, tally[size], labeled[size], passed[size])
```
