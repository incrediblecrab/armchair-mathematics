```python
import shutil
import subprocess
from collections import Counter, deque
from importlib.util import find_spec
import networkx as nx

print("executables", {s: shutil.which(s) for s in
      ("genreg", "geng", "nauty-geng", "shortg", "nauty-shortg", "g++", "clang++")}, flush=True)
print("modules", {s: find_spec(s) is not None for s in ("igraph", "pynauty", "sage")}, flush=True)

def odd_cycle(G, removed):
    parent, side = {}, {}
    for root in G:
        if root in removed or root in side:
            continue
        parent[root], side[root] = None, 0
        q = deque([root])
        while q:
            u = q.popleft()
            for v in G[u]:
                if v in removed:
                    continue
                if v not in side:
                    parent[v], side[v] = u, side[u] ^ 1
                    q.append(v)
                elif side[v] == side[u]:
                    a, b = [u], [v]
                    while a[-1] != b[-1]:
                        a.append(parent[a[-1]])
                        b.append(parent[b[-1]])
                    Z = a + b[-2::-1] if len(b) > 1 else a
                    assert len(Z) % 2 and len(set(Z)) == len(Z)
                    assert all(G.has_edge(Z[i-1], x) for i, x in enumerate(Z))
                    return Z
    return None

def analyze(G):
    dist = dict(nx.all_pairs_shortest_path_length(G))
    assert max(max(row.values()) for row in dist.values()) <= 3
    F = nx.Graph()
    F.add_nodes_from(G)
    F.add_edges_from((u, v) for u in G for v in G if u < v and dist[u][v] > 2)
    empty_D, repairs, cert, witness = False, set(), [], None
    for clique in nx.find_cliques(F):
        C = frozenset(clique)
        Z = odd_cycle(G, C)
        if Z is None:
            empty_D = True
            witness = (C, None)
            continue
        avoiding = {}
        for z in Z:
            Y = odd_cycle(G, C | {z})
            if Y is None:
                repairs.add(z)
                if witness is None:
                    witness = (C, z)
            else:
                avoiding[z] = Y
        cert.append((sorted(C), Z, avoiding))
    if witness is not None:
        C, z = witness
        H = G.subgraph(set(G) - C - {z})
        ab = nx.bipartite.color(H)
        col = {v: 2 if v in C else 3 if v == z else ab[v] for v in G}
        assert all(col[u] != col[v] or dist[u][v] > (1, 1, 2, 3)[col[u]]
                   for u in G for v in G if u < v)
    return empty_D, len(repairs), cert

P = nx.petersen_graph()
e, r, cert = analyze(P)
assert not e and not r and len(cert) == 10
print("Petersen control: maximal C =", len(cert), "successful repairs =", r, flush=True)

geng = shutil.which("nauty-geng") or shutil.which("geng")
if geng:
    n, total, hist = 16, 0, Counter()
    with subprocess.Popen([geng, "-cq", "-d3", "-D3", str(n)], stdout=subprocess.PIPE) as p:
        for line in p.stdout:
            G = nx.from_graph6_bytes(line.strip())
            total += 1
            if any(len(nx.single_source_shortest_path_length(G, v, cutoff=3)) < n for v in G):
                continue
            e, r, cert = analyze(G)
            hist["D optional" if e else r] += 1
            if not e and not r:
                print("HIT", line.strip().decode(), cert, flush=True)
                break
        else:
            assert p.wait() == 0 and total == 4060
            print("order", n, "connected cubic", total, "diameter-three histogram", dict(hist))
        if p.poll() is None:
            p.terminate()
```
