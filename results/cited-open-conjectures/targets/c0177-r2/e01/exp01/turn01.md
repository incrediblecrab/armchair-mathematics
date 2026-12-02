```python
import os, sys, shutil, tempfile, subprocess, importlib.util
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="cubic-d3-"))
print("WORK", work, flush=True)
print("TOOLS", {x: shutil.which(x) for x in
                ("geng", "nauty-geng", "genreg", "g++", "clang++")},
      {x: bool(importlib.util.find_spec(x)) for x in
       ("igraph", "pynauty", "rdkit")}, flush=True)

(work / "packing.py").write_text(r'''
import json
from pathlib import Path
from collections import Counter
import networkx as nx

def g6(G):
    return nx.to_graph6_bytes(G, header=False).strip().decode()

def solve(G):
    n = len(G)
    assert set(G) == set(range(n)) and all(d == 3 for _, d in G.degree())
    assert not G.is_directed() and not G.is_multigraph() and not nx.number_of_selfloops(G)
    D = dict(nx.all_pairs_shortest_path_length(G))
    assert all(len(row) == n and max(row.values()) <= 3 for row in D.values())
    H = nx.Graph()
    H.add_nodes_from(G)
    H.add_edges_from((u,v) for u in G for v in G if u < v and D[u][v] > 2)
    good, failures = {}, {}
    for z in [None, *range(n)]:
        allowed = set(G) - {z}
        for A in nx.find_cliques(H.subgraph(allowed)):
            R = G.subgraph(allowed - set(A))
            if nx.is_bipartite(R):
                sides = nx.bipartite.color(R)
                C = [[u for u in R if sides[u] == b] for b in (0,1)]
                C += [sorted(A), [] if z is None else [z]]
                assert sorted(sum(C, [])) == list(range(n))
                assert all(D[u][v] > s for B,s in zip(C,(1,1,2,3))
                           for i,u in enumerate(B) for v in B[:i])
                good[z] = C
                break
    if not good:
        for z in [None, *range(n)]:
            allowed = set(G) - {z}
            rows = []
            for A in nx.find_cliques(H.subgraph(allowed)):
                R = G.subgraph(allowed - set(A))
                cycle = next(c for c in nx.cycle_basis(R) if len(c) % 2)
                assert len(set(cycle)) == len(cycle) and len(cycle) >= 3
                assert all(R.has_edge(v, cycle[i-1]) for i,v in enumerate(cycle))
                rows.append([sorted(A),cycle])
            failures[str(z)] = rows
    return good, failures

def survey(n, graphs, folder):
    hist, seen, checked = Counter(), 0, 0
    for G in graphs:
        seen += 1
        if not nx.is_connected(G) or nx.diameter(G) > 3:
            continue
        checked += 1
        good, bad = solve(G)
        hist[len(good)] += 1
        if bad:
            control = n == 10 and nx.is_isomorphic(G, nx.petersen_graph())
            name = ("petersen" if control else "candidate") + f"-{n}-{checked}.json"
            path = Path(folder) / name
            path.write_text(json.dumps({"graph6":g6(G),"cases":bad}))
            print("ZERO", "Petersen" if control else "NON-PETERSEN", g6(G),
                  "cases", sum(map(len,bad.values())), "file", path, flush=True)
    print("ORDER", n, "input", seen, "diam<=3", checked,
          "histogram(#working z including unused : #graphs)", dict(sorted(hist.items())),
          flush=True)
''')
sys.path.insert(0, str(work))
import networkx as nx
from packing import solve, survey, g6
from itertools import combinations
from collections import defaultdict

P = nx.petersen_graph()
Q = nx.circular_ladder_graph(5)
for label, G in [("Petersen", P), ("pentagonal prism", Q)]:
    good, bad = solve(G)
    print("CONTROL", label, "diam", nx.diameter(G), "working z", list(good),
          "sample partition", next(iter(good.values()), None),
          "negative cases", sum(map(len,bad.values())), flush=True)
    assert (not good) == (label == "Petersen")

def small_census(n):
    # Connected BFS labellings: when processing row i, newly discovered
    # neighbours get consecutive labels. Older unsaturated neighbours are
    # chosen in every possible way; exact isomorphism removes duplicates.
    adj = [0]*n
    buckets = defaultdict(list)
    def visit(i,k):
        if i == n:
            G = nx.Graph()
            G.add_nodes_from(range(n))
            G.add_edges_from((u,v) for u in range(n) for v in range(u)
                             if adj[u] >> v & 1)
            key = tuple(sorted(sum((adj[u] & adj[v]).bit_count()
                                   for v in G[u]) for u in G))
            if not any(nx.is_isomorphic(G,H) for H in buckets[key]):
                buckets[key].append(G)
                yield G
            return
        if i == k:
            return
        d = 3 - adj[i].bit_count()
        old = [v for v in range(i+1,k)
               if not (adj[i] >> v & 1) and adj[v].bit_count() < 3]
        for t in range(max(0,d-(n-k)), min(len(old),d)+1):
            k1 = k+d-t
            for S in combinations(old,t):
                T = S + tuple(range(k,k1))
                for v in T:
                    adj[i] ^= 1 << v
                    adj[v] ^= 1 << i
                yield from visit(i+1,k1)
                for v in T:
                    adj[i] ^= 1 << v
                    adj[v] ^= 1 << i
    yield from visit(0,1)

geng = shutil.which("geng") or shutil.which("nauty-geng")
def generated(n):
    with subprocess.Popen([geng,"-q","-c","-d3","-D3",str(n)],
                          stdout=subprocess.PIPE) as p:
        for line in p.stdout:
            yield nx.from_graph6_bytes(line.strip())
        assert p.wait() == 0

for n in range(4, (16 if geng else 10)+1, 2):
    survey(n, generated(n) if geng else small_census(n), work)
```
