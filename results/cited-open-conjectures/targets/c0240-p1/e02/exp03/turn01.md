```python
from collections import Counter
from itertools import combinations
import networkx as nx

n = 31
M = (1, 5, 25)

def rep(x):
    return min(a*x % n for a in M)

def mask(xs):
    return sum(1 << x for x in xs)

def mul5(p):
    return mask(5*i % n for i in range(n) if p >> i & 1)

reps = sorted({rep(x) for x in range(1, n)})
triples = [
    T for T in combinations(reps, 3)
    if T == min(tuple(sorted(rep(a*x) for x in T)) for a in range(1, n))
]
assert len(triples) == 12

def enumerate_shape(T, zero):
    D = {a*x % n for a in M for x in T}
    if zero:
        D.add(0)
    blocks = [mask((x+t) % n for x in D) for t in range(n)]
    placements = {}
    for t, b in enumerate(blocks):
        h = b
        while True:
            placements[h] = placements.get(h, 0) | (1 << t)
            if h == 0:
                break
            h = (h-1) & b

    counts = Counter(placements.values())
    assert sum(w for p, w in counts.items() if p & 1) == 2**len(D)
    assert sum(p.bit_count()*w for p, w in counts.items()) == n * 2**len(D)
    vertices = []
    for p in sorted(counts):
        if p.bit_count() < 2:
            continue
        q = mul5(p)
        orbit = tuple(sorted({p, q, mul5(q)}))
        if p != orbit[0]:
            continue
        assert all(counts[s] == counts[p] for s in orbit)
        if all(s & t for s, t in combinations(orbit, 2)):
            vertices.append((orbit, sum(counts[s] for s in orbit)))
    return blocks, placements, vertices

ranked = []
for T in triples:
    for zero in (False, True):
        _, _, V = enumerate_shape(T, zero)
        ranked.append((sum(w for _, w in V), T, zero, V))
ranked.sort(key=lambda row: (-row[0], row[1], row[2]))

print("T gives least representatives of the three cosets; bit i denotes residue i.")
print("rank T add0 vertices surviving_weight core_weight outside_neighborhood_UB"
      " exact_filtered_max exact_max_using_outside maximal_cliques", flush=True)

for rank, (total, T, zero, V) in enumerate(ranked, 1):
    g = nx.Graph()
    g.add_nodes_from(range(len(V)))
    for i, (orbit, _) in enumerate(V):
        for j in range(i):
            if all(p & q for p in orbit for q in V[j][0]):
                g.add_edge(i, j)

    # Every mask of a core vertex contains placement 0; the core is a clique.
    core = {i for i, (orb, _) in enumerate(V) if all(p & 1 for p in orb)}
    weight = [w for _, w in V]
    core_w = sum(weight[i] for i in core)
    outside_ub = max((weight[i] + sum(weight[j] for j in g[i])
                      for i in g if i not in core), default=0)

    best = outside_best = num = 0
    winner = ()
    # Positive weights imply that an optimum occurs among maximal cliques.
    for clique in nx.find_cliques(g):
        num += 1
        w = sum(weight[i] for i in clique)
        if any(i not in core for i in clique):
            outside_best = max(outside_best, w)
        if w > best:
            best, winner = w, tuple(clique)
    assert best == max(core_w, outside_best) and outside_best <= outside_ub
    print(rank, T, int(zero), len(V), total, core_w, outside_ub,
          best, outside_best, num, flush=True)

    if best > 2**(9 + int(zero)):
        blocks, placements, _ = enumerate_shape(T, zero)
        selected = {p for i in winner for p in V[i][0]}
        holes = [h for h, p in placements.items() if p in selected]
        assert len(holes) == len(set(holes)) == best
        assert {mul5(h) for h in holes} == set(holes)
        for i, h in enumerate(holes):
            for k in holes[:i+1]:
                assert any(((h | k) & ~b) == 0 for b in blocks)
        print("VERIFIED WINNER: D =", [i for i in range(n) if blocks[0] >> i & 1],
              "size =", best, "exact placement masks (hex) =",
              [hex(p) for p in sorted(selected)], flush=True)
        break
```
