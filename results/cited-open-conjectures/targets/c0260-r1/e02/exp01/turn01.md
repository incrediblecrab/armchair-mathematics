```python
from itertools import combinations
from collections import Counter
import networkx as nx

def edge(u, v):
    return tuple(sorted((u, v)))

def necklace(t):
    assert t >= 3 and t % 3 == 0
    G = nx.Graph()
    blocks = []
    for i in range(t):
        x = 8*i
        # Local vertex order: x, w, a0, a1, a2, b0, b1, b2.
        block = [edge(x, 8*((i+1) % t)), edge(x, x+1),
                 edge(x+1, x+2), edge(x+1, x+5)]
        block += [edge(x+2+p, x+5+q) for p in range(3) for q in range(3)
                  if (p, q) != (0, 0)]
        blocks.append(block)
        G.add_edges_from(block)
    assert (len(G), G.number_of_edges()) == (8*t, 12*t)
    assert nx.is_connected(G) and all(d == 3 for _, d in G.degree())
    return G, blocks

def coloring(blocks, j):
    k = 10-3*j
    palette = list("1234567"[:k])
    c = {}
    for i, block in enumerate(blocks):
        incoming, outgoing = str(1+(i-1) % 3), str(1+i % 3)
        c[block[0]], c[block[1]] = outgoing, "A"
        free = [s for s in palette if s not in (incoming, outgoing)]
        c[block[2]], c[block[3]] = free[:2]
        rest = iter(s for s in palette if s not in free[:2])
        pq = [(p, q) for p in range(3) for q in range(3) if (p, q) != (0, 0)]
        for e, (p, q) in zip(block[4:], pq, strict=True):
            if q == (p+1) % 3:
                c[e] = "A"
            elif j == 2 and q == (p-1) % 3:
                c[e] = "B"
            else:
                c[e] = next(rest)
        assert next(rest, None) is None
    return c

for t in (3, 6, 9, 12, 30, 300):
    G, blocks = necklace(t)
    L = nx.relabel_nodes(nx.line_graph(G), lambda e: edge(*e))
    near = {e: nx.single_source_shortest_path_length(L, e, cutoff=2) for e in L}

    for block in blocks:
        assert all(f in near[e] for e, f in combinations(block[2:], 2))
    if t == 3:
        F = blocks[0][2:]
        distances = Counter(near[e][f] for e, f in combinations(F, 2))
        masks = {1: [], 2: []}
        for mask in range(1 << len(F)):
            pairs = list(combinations([e for n, e in enumerate(F) if mask >> n & 1], 2))
            for s in masks:
                if all(near[e].get(f, 3) > s for e, f in pairs):
                    masks[s].append(mask)
        m1, ind = (max(m.bit_count() for m in masks[s]) for s in (1, 2))
        m2 = max((a | b).bit_count() for a in masks[1] for b in masks[1] if not a & b)
        print("lobe distance histogram:", dict(sorted(distances.items())))
        print("lobe capacities (one ordinary, two ordinary, one induced):", m1, m2, ind)
        assert (m1, m2, ind) == (3, 6, 1)

    for j in (1, 2):
        k = 10-3*j
        c = coloring(blocks, j)
        assert set(c) == set(L)
        for e in L:
            for f, d in near[e].items():
                if e < f and c[e] == c[f]:
                    assert d > (1 if c[e] in "AB" else 2), (t, j, e, f, d)
        deficits = []
        for h in range(3, k+1):
            missing = sum(s.isdigit() and int(s) > h for s in c.values())
            lower_bound = t*(10-3*j-h)
            assert missing == lower_bound
            deficits.append(missing)
        if t == 3:
            print("j =", j, "three certificate blocks:", ["".join(c[e] for e in b) for b in blocks])
        print(f"t={t} j={j} exact deficits for h=3..{k}: {deficits}")
```
