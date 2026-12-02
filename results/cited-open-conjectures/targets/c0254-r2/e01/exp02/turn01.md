```python
from collections import Counter
from itertools import combinations, product
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22

# Vertex 0 is the hub; number each arm in preorder, left subtree first.
T = nx.Graph()
T.add_node(0)

def grow(parent, m, leaves):
    v = len(T)
    T.add_edge(parent, v)
    if m == 1:
        leaves.append(v)
    else:
        grow(v, m // 2, leaves)
        grow(v, m - m // 2, leaves)

base = []
for _ in range(3):
    leaves = []
    grow(0, 7, leaves)
    base.append([leaves[(3 * i) % 7] for i in range(7)])
assert len(T) == 40 and nx.is_tree(T)

# Variables 1..40 encode black vertices. Two free slack bits make
# sum(x_1,...,x_42) == 21 equivalent, after projection, to 19..21 black.
card = CardEnc.equals(lits=list(range(1, 43)), bound=21,
                      encoding=EncType.seqcounter).clauses
full = (1 << 40) - 1
stats = Counter()
triple_id = {}
graph_signatures = []
witnesses = set()
unsat = []
example = None

for a, b, c, d in product(range(7), repeat=4):
    A, B, C = [cycle.copy() for cycle in base]
    A[a], B[b] = B[b], A[a]
    B[c], C[d] = C[d], B[c]
    G = T.copy()
    for cycle in (A, B, C):
        G.add_edges_from(zip(cycle, cycle[1:] + cycle[:1]))
    assert len(G) == 40 and G.number_of_edges() == 60
    assert nx.number_of_selfloops(G) == 0 and all(k == 3 for _, k in G.degree())
    group = "same B position" if b == c else "distinct B positions"
    if nx.has_bridges(G):
        stats[group, "has bridge"] += 1
        continue

    triples = sorted({tuple(sorted((u, v, w))) for v in G
                      for u, w in combinations(G[v], 2)})
    with Minisat22(bootstrap_with=card) as solver:
        for t in triples:
            solver.add_clause([v + 1 for v in t])
            solver.add_clause([-(v + 1) for v in t])
        # Prefer an exact bisection; drop BOTH assumptions if that fails.
        exact = solver.solve(assumptions=[41, -42])
        if not exact and not solver.solve():
            unsat.append((a, b, c, d))
            stats[group, "UNSAT 19..21"] += 1
            continue
        model = solver.get_model()

    black = {lit - 1 for lit in model if 1 <= lit <= 40}
    white = set(G) - black
    sizes = [len(comp) for side in (black, white)
             for comp in nx.connected_components(G.subgraph(side))]
    assert abs(len(black) - len(white)) <= 2 and max(sizes) <= 2
    assert exact == (len(black) == 20)
    mask = sum(1 << v for v in black)
    if mask & 1:
        mask ^= full
    if example is None:
        example = ((a, b, c, d), f"{mask:010x}", sorted(Counter(sizes).items()))
    stats[group, "20:20" if exact else "19:21 only"] += 1
    witnesses.add(mask)
    signature = 0
    for t in triples:
        signature |= 1 << triple_id.setdefault(t, len(triple_id))
    graph_signatures.append(signature)

print("Census by swap tuple (not by isomorphism class):", sorted(stats.items()))
print("Unrestricted UNSAT tuples:", unsat)
print("First SAT tuple, black mask, (component size, multiplicity):", example)
assert sum(stats.values()) == 7**4

# Compress the positive certificates. A mask covers a tuple iff none of
# that graph's NAE triples is all black or all white.
if graph_signatures:
    tmask = [0] * len(triple_id)
    for t, i in triple_id.items():
        tmask[i] = sum(1 << v for v in t)
    cover = {}
    for mask in sorted(witnesses, key=lambda x: (x.bit_count() != 20, x)):
        bad = sum(1 << i for i, t in enumerate(tmask) if (mask & t) in (0, t))
        cover[mask] = sum(1 << j for j, sig in enumerate(graph_signatures)
                          if not (bad & sig))
    remaining = (1 << len(graph_signatures)) - 1
    certificate = []
    while remaining:
        mask = max(cover, key=lambda x: (cover[x] & remaining).bit_count())
        n = (cover[mask] & remaining).bit_count()
        assert n and 19 <= mask.bit_count() <= 21
        certificate.append((f"{mask:010x}", n))
        remaining &= ~cover[mask]
    print("Cover certificate (black mask, newly covered tuple count):", certificate)
```
