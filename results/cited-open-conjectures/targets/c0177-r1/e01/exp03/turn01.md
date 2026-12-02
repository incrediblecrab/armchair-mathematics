```python
from collections import Counter, deque
from itertools import combinations, permutations, product
import networkx as nx

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def port_orders(neighbours):
    a, *rest = sorted(neighbours)
    return [(a,) + p for p in permutations(rest) if p[0] < p[-1]]

def solve(G, cells):
    n = len(G)
    full = (1 << n) - 1
    adj = [tuple(G[v]) for v in range(n)]
    dist = dict(nx.all_pairs_shortest_path_length(G))
    balls = {r: [sum(1 << u for u, d in dist[v].items() if d <= r)
                 for v in range(n)] for r in (2, 3)}

    def packings(pool, size):
        if size == 0:
            yield 0
            return
        while pool.bit_count() >= size:
            bit = pool & -pool
            pool ^= bit
            v = bit.bit_length() - 1
            for tail in packings(pool & ~balls[3][v], size - 1):
                yield bit | tail

    def residual_odd_cycle(live):
        parity = [-1] * n
        parent = [-1] * n
        for root in bits(live):
            if parity[root] != -1:
                continue
            parity[root] = 0
            q = deque([root])
            while q:
                u = q.popleft()
                for v in adj[u]:
                    if not (live >> v) & 1:
                        continue
                    if parity[v] == -1:
                        parity[v] = parity[u] ^ 1
                        parent[v] = u
                        q.append(v)
                    elif parity[v] == parity[u]:
                        # Equal-parity endpoints of a BFS conflict have equal depth.
                        x, y = u, v
                        cycle = 0
                        while x != y:
                            cycle |= (1 << x) | (1 << y)
                            x, y = parent[x], parent[y]
                        return cycle | (1 << x)
        return 0

    def extend(A, B, eligible):
        removed = A | B
        choices = None
        for cell in cells:
            if cell & removed:
                continue
            opts = cell & eligible
            if not opts:
                return None
            if choices is None or opts.bit_count() < choices.bit_count():
                choices = opts
        if choices is None:
            cycle = residual_odd_cycle(full ^ removed)
            if not cycle:
                return A
            choices = cycle & eligible
        for v in bits(choices):
            ans = extend(A | (1 << v), B, eligible & ~balls[2][v])
            if ans is not None:
                return ans
        return None

    # Each cell has diameter at most two, so no 3-packing exceeds six.
    for size in range(len(cells) + 1):
        for B in packings(full, size):
            A = extend(0, B, full ^ B)
            if A is None:
                continue
            H = G.subgraph(list(bits(full ^ (A | B))))
            low = nx.bipartite.color(H)
            classes = ([v for v in H if low[v] == 0],
                       [v for v in H if low[v] == 1],
                       list(bits(A)), list(bits(B)))
            assert sorted(v for C in classes for v in C) == list(range(n))
            for C, r in zip(classes, (1, 1, 2, 3)):
                assert all(dist[x][y] > r for x, y in combinations(C, 2))
            return classes
    return None

for k in (3, 4, 5):
    base = nx.complete_graph(6)
    base.remove_edges_from((i, (i + 1) % k) for i in range(k))
    ports = sorted((i, j) for i in base for j in base[i])
    idx = {p: v for v, p in enumerate(ports)}
    links = [(idx[i, j], idx[j, i]) for i, j in base.edges()]
    cells = [sum(1 << idx[i, j] for j in base[i]) for i in base]
    hist = Counter()
    failures = 0
    hardest = -1
    for orders in product(*(port_orders(base[i]) for i in range(6))):
        G = nx.Graph()
        G.add_edges_from(links)
        for i, order in enumerate(orders):
            nx.add_cycle(G, [idx[i, j] for j in order])
        assert len(G) == 30 - 2*k and nx.is_connected(G)
        assert all(d == 3 for _, d in G.degree())
        C = solve(G, cells)
        if C is None:
            failures += 1
            if failures == 1:
                print("FIRST UNCOLOURABLE:", k, orders, flush=True)
            continue
        b = len(C[3])
        hist[b] += 1
        if b > hardest:
            hardest = b
            example = (orders, [[ports[v] for v in sorted(S)] for S in C])
    assert sum(hist.values()) + failures == 12**(6-k)
    print("k =", k, "minimum |B| histogram =", dict(sorted(hist.items())),
          "uncolourable =", failures, flush=True)
    if hist:
        print("Example attaining largest minimum |B| (orders; 1a,1b,2,3):",
              example, flush=True)
```
