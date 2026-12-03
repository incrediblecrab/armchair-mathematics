```python
from collections import deque
from fractions import Fraction
from itertools import count, product
import networkx as nx

def build(k, t):
    G, ids, squares = nx.Graph(), count(), []
    for i in range(t):
        a = squares[-1][2] if i else next(ids)
        b, c, d = (next(ids) for _ in range(3))
        G.add_edges_from(product((a, b), (c, d)))
        squares.append((a, b, c, d))

    def path(u, v, length):
        p = [u] + [next(ids) for _ in range(length - 1)] + [v]
        nx.add_path(G, p)
        return p

    a, b = squares[0][:2]
    cycle = path(a, b, 2*k + 1)
    order = cycle.copy()
    for i, (a, b, c, d) in enumerate(squares):
        cycle.append(d)
        order.extend((c, d))
        if i + 1 < t:
            p = path(d, squares[i+1][1], 2*k - 1)
            cycle.extend(p[1:])
            order.extend(p[1:])
        else:
            p = path(d, c, 2*k + 1)
            cycle.extend(p[1:])
            order.extend(p[1:-1])
    cycle.extend(q[2] for q in reversed(squares[:-1]))
    assert len(set(cycle)) == len(cycle) == len(G)
    assert len(set(order)) == len(order) == len(G)
    assert all(G.has_edge(u, cycle[(j+1) % len(G)]) for j, u in enumerate(cycle))
    return G, cycle, order

def independence_number(G, order):
    # For each selected subset of the live frontier, retain the best total.
    pos = {v: i for i, v in enumerate(order)}
    earlier, expire = [], [0] * len(G)
    for i, v in enumerate(order):
        neighbors = [pos[w] for w in G[v]]
        earlier.append(sum(1 << j for j in neighbors if j < i))
        expire[max([i] + neighbors)] |= 1 << i
    dp = {0: 0}
    for i, conflict in enumerate(earlier):
        nxt = {}
        for mask, value in dp.items():
            m = mask & ~expire[i]
            nxt[m] = max(nxt.get(m, -1), value)
            if not (mask & conflict):
                m = (mask | (1 << i)) & ~expire[i]
                nxt[m] = max(nxt.get(m, -1), value + 1)
        dp = nxt
    assert set(dp) == {0}
    return dp[0]

def odd_girth(G):
    # Shortest path between opposite parity copies of the same vertex.
    n = len(G)
    adj = [tuple(2*w + 1 - (x % 2) for w in G[x//2]) for x in range(2*n)]
    best = 2*n + 1
    for v in G:
        root = 2*v
        dist = [-1] * (2*n)
        dist[root] = 0
        q = deque([root])
        while q:
            x = q.popleft()
            nd = dist[x] + 1
            if nd >= best:
                break
            if root+1 in adj[x]:
                best = nd
                break
            for y in adj[x]:
                if dist[y] == -1:
                    dist[y] = nd
                    q.append(y)
    return best

cases = list(product(range(1, 13), range(1, 25))) + [(2, 100), (40, 6)]
samples = {(1, 1), (2, 1), (2, 4), (2, 100), (3, 4), (12, 24), (40, 6)}
defects = set()
for k, t in cases:
    G, cycle, order = build(k, t)
    n = len(G)
    alpha = independence_number(G, order)
    g = odd_girth(G)
    assert nx.number_of_selfloops(G) == 0 and nx.check_planarity(G)[0]
    assert (n, alpha, g) == ((2*k+1)*t + 2*k+3, k*t+k+1, 2*k+3), (k, t)

    # Vertex j on the Hamilton cycle receives alpha consecutive residues
    # modulo n, starting at j*alpha. Check the actual sets on every edge.
    full, interval = (1 << n) - 1, (1 << alpha) - 1
    colors = {}
    for j, v in enumerate(cycle):
        bits = interval << ((j*alpha) % n)
        colors[v] = (bits & full) | (bits >> n)
    assert all(m.bit_count() == alpha for m in colors.values())
    assert all(not (colors[u] & colors[v]) for u, v in G.edges), (k, t)

    defect = k*n - (2*k+1)*alpha
    defects.add(defect)
    if (k, t) in samples:
        print(f"k={k} t={t}: n={n} alpha={alpha} odd_girth={g}"
              f" chi_f={Fraction(n, alpha)} gap={Fraction(-defect, k*alpha)}")
    if (k, t) == (3, 4):
        pos = {v: j for j, v in enumerate(cycle)}
        chords = [sorted((pos[u], pos[v])) for u, v in G.edges
                  if (pos[u]-pos[v]) % n not in (1, n-1)]
        print("k=3,t=4: add these chords to the cyclically numbered C_37:",
              sorted(chords))
print("Verified cases:", len(cases), "distinct signed defects:", sorted(defects))
```
