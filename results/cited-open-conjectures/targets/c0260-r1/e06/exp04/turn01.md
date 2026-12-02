```python
from itertools import combinations
import networkx as nx
from pysat.solvers import Solver

# Vertices 0,1 are the centers; 2,3,4 are the ports for leaves 5,6,7 (b,c,d).
# Each word consists of four triples, each ordered b,c,d.
swap = (0, 2, 1)
sigma = tuple(3 * (p // 3) + swap[p % 3] for p in range(12))

def layer(i, t=None):
    j = i + 1 if t is None else (i + 1) % t
    seam = t is not None and i == t - 1
    return ([((i, h), (i, 2 + r)) for h in range(2) for r in range(3)]
            + [((i, 2 + r), (i, 5 + r)) for r in range(3)]
            + [((i, 5 + r), (j, 5 + (swap[r] if seam else r))) for r in range(3)])

# Local constraints of the transfer matrix. One line-graph step changes
# the edge's layer by at most one, so two steps need offsets only up to 2.
strip = nx.Graph()
for i in range(-2, 5):
    strip.add_edges_from(layer(i))
local = []
for p, e in enumerate(layer(0)):
    for offset in range(3):
        for q, f in enumerate(layer(offset)):
            if offset == 0 and q <= p:
                continue
            if set(e).intersection(f):
                local.append((p, offset, q, 1))
            elif any(strip.has_edge(u, v) for u in e for v in f):
                local.append((p, offset, q, 2))

def full_weight(patterns):
    # Test the top possible max-plus weight: every transition must score 12.
    # A repeated symbol identifies entire layer words, never individual colors.
    symbols = sorted(set("".join(patterns)))
    def var(a, p, c):
        return 1 + 72 * symbols.index(a) + 6 * p + c
    with Solver(name="g4") as s:
        for a in symbols:
            for p in range(12):
                vs = [var(a, p, c) for c in range(6)]
                s.add_clause(vs)
                for x, y in combinations(vs, 2):
                    s.add_clause([-x, -y])
        for pat in patterns:
            t = len(pat)
            for i, a in enumerate(pat):
                for p, offset, q, d in local:
                    wraps, j = divmod(i + offset, t)
                    slot = sigma[q] if wraps % 2 else q
                    for c in range(0 if d == 1 else 2, 6):
                        s.add_clause([-var(a, p, c), -var(pat[j], slot, c)])
        if not s.solve():
            return None
        pos = set(s.get_model())
        return {a: "".join(str(next(c for c in range(6) if var(a, p, c) in pos))
                           for p in range(12)) for a in symbols}

def verify(pat, words):
    # Independent check on the actual finite graph, including its twisted seam.
    t = len(pat)
    edges = [e for i in range(t) for e in layer(i, t)]
    G = nx.Graph(edges)
    assert (len(G), G.number_of_edges()) == (8*t, 12*t)
    assert nx.is_connected(G) and all(d == 3 for _, d in G.degree())
    L = nx.line_graph(G)
    key = {frozenset(e): e for e in L}
    colors = "".join(words[a] for a in pat)
    minima = [float("inf")] * 6
    for i, e in enumerate(edges):
        dist = nx.single_source_shortest_path_length(L, key[frozenset(e)])
        c = int(colors[i])
        for j in range(i):
            if colors[j] == colors[i]:
                minima[c] = min(minima[c], dist[key[frozenset(edges[j])]])
    assert all(d >= (2 if c < 2 else 3) for c, d in enumerate(minima))
    return minima

for pat in ("ABCDE", "ABCDEFG"):
    w = full_weight([pat])  # unrestricted: every layer has its own word
    if w is None:
        print("Unrestricted full weight UNSAT at t =", len(pat), flush=True)
    else:
        print("t =", len(pat), "C =", 12*len(pat),
              "words =", " ".join(w[a] for a in pat),
              "minimum distances =", verify(pat, w), flush=True)

# Seek a single certificate for every odd length, independently of the cited
# theorem. Each insertion of PQ at the front reuses the same local triples.
for base in ("PQPQR", "PQPSR", "PQRST"):
    extended = "PQ" + base
    w = full_weight([base, extended])
    if w is not None:
        print("Pump certificate: (PQ)^k followed by", base, "for k >= 0")
        print("words =", w)
        for k in range(4):
            pat = "PQ"*k + base
            print("t =", len(pat), "minimum distances =", verify(pat, w))
        break
else:
    print("No common certificate for the three tested pumping templates.")
```
