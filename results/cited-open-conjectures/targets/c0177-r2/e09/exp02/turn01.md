```python
from itertools import permutations, product, combinations
from collections import Counter
import networkx as nx
import numpy as np

P = tuple(permutations(range(3)))
I = (0, 1, 2)
seed = ((1, 0, 2), (2, 1, 0), (2, 0, 1))
def mul(p, q):
    return tuple(p[i] for i in q)
def generates(t):
    seen, todo = {I}, [I]
    while todo:
        g = todo.pop()
        for p in t:
            h = mul(g, p)
            if h not in seen:
                seen.add(h)
                todo.append(h)
    return len(seen) == 6
def canon(t):
    return min(tuple(mul(mul(g, p), tuple(g.index(i) for i in I)) for p in t)
               for g in P)

orbits = Counter(canon(t) for t in product(P, repeat=3) if generates(t))
assert len(orbits) == 28 and set(orbits.values()) == {6}
reps = [seed] + sorted(set(orbits) - {canon(seed)})

names = [''.join(p) for p in combinations('12345', 2)]
ix = names.index
edges = [(u, v) for u, v in combinations(names, 2) if set(u).isdisjoint(v)]
core = [ix(v) for v in names if v not in ('12', '34')]
Q = nx.Graph()
Q.add_nodes_from(core)
Q.add_edges_from((ix(u), ix(v)) for u, v in edges if ix(u) in core and ix(v) in core)
R = np.array([1, 1, 2, 3])
states = np.array(list(product(range(4), repeat=8)), dtype=np.uint8)
for i, j in combinations(range(8), 2):
    x, y = states[:, i], states[:, j]
    d = nx.shortest_path_length(Q, core[i], core[j])
    states = states[(x != y) | (R[x] < d)]
assert len(states) == 108
pairs = np.array(list(permutations(range(4), 2)), dtype=np.uint8)

def graph(t):
    seam = dict(zip([('12', '35'), ('12', '45'), ('34', '15'), ('34', '25')], (I,) + t))
    G = nx.Graph()
    G.add_nodes_from(range(30))
    for u, v in edges:
        if (v, u) in seam:
            u, v = v, u
        p = seam.get((u, v), I)
        for s in I:
            G.add_edge(10*s + ix(u), 10*p[s] + ix(v))
    assert nx.is_connected(G) and all(d == 3 for _, d in G.degree())
    return G

def test(t):
    G = graph(t)
    D = np.array([[ds[v] for v in range(30)] for ds in
                  (nx.single_source_shortest_path_length(G, u) for u in range(30))])
    blocks = [[10*s + ix(v) for v in ('12', '34')] for s in I]
    blocks += [[10*s + v for v in core] for s in I]
    domains = []
    for k, block in enumerate(blocks):
        a = pairs if k < 3 else states
        for i, j in combinations(range(len(block)), 2):
            x, y = a[:, i], a[:, j]
            a = a[(x != y) | (R[x] < D[block[i], block[j]])]
        domains.append(a)
    allow = {}
    for k, l in combinations(range(6), 2):
        ok = np.ones((len(domains[k]), len(domains[l])), dtype=bool)
        for i, u in enumerate(blocks[k]):
            for j, v in enumerate(blocks[l]):
                if D[u, v] <= 3:
                    x, y = domains[k][:, i, None], domains[l][None, :, j]
                    ok &= (x != y) | (R[x] < D[u, v])
        allow[k, l] = [int.from_bytes(row.tobytes(), 'little')
                       for row in np.packbits(ok, axis=1, bitorder='little')]
    witness = None
    def join(k, masks, path):
        nonlocal witness
        m = masks[0]
        if k == 5:
            if witness is None and m:
                witness = path + [(m & -m).bit_length() - 1]
            return m.bit_count()
        total = 0
        while m:
            bit = m & -m
            m ^= bit
            h = bit.bit_length() - 1
            rest = [mask & allow[k, l][h] for l, mask in enumerate(masks[1:], k+1)]
            if all(rest):
                total += join(k+1, rest, path + [h])
        return total
    count = join(0, [(1 << len(a)) - 1 for a in domains], [])
    if not count:
        return 0, None, None
    col = [-1]*30
    for block, a, h in zip(blocks, domains, witness):
        for v, c in zip(block, a[h]):
            col[v] = int(c)
    mins = tuple(min((int(D[u, v]) for u, v in combinations(range(30), 2)
                      if col[u] == col[v] == c), default=31) for c in range(4))
    assert min(col) >= 0 and all(d > r for d, r in zip(mins, R))
    return count, ' '.join(''.join(map(str, col[10*s:10*s+10])) for s in I), mins

def fmt(t):
    return '/'.join(''.join(map(str, p)) for p in t)

print("Per-sheet order:", ' '.join(names))
counts = []
for t in reps:
    n, w, mins = test(t)
    print(fmt(t), n, w, mins, flush=True)
    counts.append(n)
print("Histogram (labelled full tuples : number of representatives):", sorted(Counter(counts).items()))
print("Total over representatives:", sum(counts))
```
