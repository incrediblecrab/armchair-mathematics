```python
from itertools import combinations, permutations

def pair(a, b):
    return (a, b) if a < b else (b, a)

labels = list(combinations(range(1, 7), 2))
label = {x: i for i, x in enumerate(labels, 1)}
edges = list(combinations(range(16), 2))
eid = {e: i for i, e in enumerate(edges)}
star = [sum(1 << i for i, e in enumerate(edges) if v in e) for v in range(16)]

G, edge_action = [], []
for perm in permutations(range(1, 7)):
    if sum(a > b for a, b in combinations(perm, 2)) % 2:
        continue
    p = (0,) + perm
    g = (0,) + tuple(label[pair(p[a], p[b])] for a, b in labels)
    G.append(g)
    edge_action.append(tuple(eid[pair(g[a], g[b])] for a, b in edges))
assert len(G) == 360

def invariant_seeds(neighbors, H):
    forced = sum(1 << eid[0, a] for a in neighbors)
    pending = {i for i, (a, b) in enumerate(edges) if a != 0}
    buckets = [[] for _ in range(16)]
    while pending:
        i = min(pending)
        orbit = {edge_action[h][i] for h in H}
        assert orbit <= pending
        pending -= orbit
        mask = sum(1 << j for j in orbit)
        if all((mask & s).bit_count() <= 2 for s in star):
            v = min(edges[j][0] for j in orbit)
            buckets[v].append(mask)

    # Decide each orbit at its least endpoint. At most two orbits
    # can be selected there, since each contributes at least one edge.
    options = [[[] for _ in range(3)] for _ in range(16)]
    for v in range(1, 16):
        for n in range(3):
            for choice in combinations(buckets[v], n):
                mask = sum(choice)  # distinct edge orbits are disjoint
                d = (mask & star[v]).bit_count()
                if d <= 2:
                    options[v][d].append(mask)

    def visit(v, seed):
        if v == 16:
            assert all((seed & s).bit_count() == 2 for s in star)
            yield seed
            return
        need = 2 - (seed & star[v]).bit_count()
        if need >= 0:
            for mask in options[v][need]:
                yield from visit(v + 1, seed | mask)

    yield from visit(1, forced)

def search(rep):
    H, transversal = [], {}
    for h, g in enumerate(G):
        image = pair(g[rep[0]], g[rep[1]])
        transversal.setdefault(image, h)
        if image == rep:
            H.append(h)
    assert len(H) * len(transversal) == 360

    total, survivors = 0, []
    for seed in invariant_seeds(rep, H):
        total += 1
        support = [i for i in range(120) if seed >> i & 1]
        developed = []
        for h in transversal.values():
            image = sum(1 << edge_action[h][i] for i in support)
            if image != seed and (image & seed).bit_count() != 2:
                break
            developed.append(image)
        else:
            assert len(set(developed)) == len(transversal)
            assert all((x & y).bit_count() == 2 for x, y in combinations(developed, 2))
            survivors.append(developed)
    print("neighbor pair:", tuple(labels[i-1] for i in rep),
          "stabilizer:", len(H), "orbit size:", len(transversal),
          "invariant 2-factors:", total, "internally valid orbits:", len(survivors))
    return survivors

intersecting = search((label[1, 2], label[1, 3]))
disjoint = search((label[1, 2], label[3, 4]))
pencil = [s | (1 << 120) for s in star]
count = 0
for A in intersecting:
    for D in disjoint:
        rows = pencil + A + D
        assert len(rows) == 121 and all(r.bit_count() == 16 for r in rows)
        if all((x & y).bit_count() == 2 for x, y in combinations(rows, 2)):
            count += 1
            print("Biplane row masks (bit 120 is p):", [hex(r) for r in rows])
print("Compatible orbit pairs:", count)
```
