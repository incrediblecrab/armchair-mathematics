```python
import gzip
import json
import shutil
import subprocess
import tempfile
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Solver

work = Path(tempfile.mkdtemp(prefix="three-port-packing-"))
print("workspace", work, flush=True)

def g6(g):
    return nx.to_graph6_bytes(g, header=False).strip().decode("ascii")

# First test the three skeletons directly, with Petersen minus vertex 0
# at every vertex. Sorted neighbours specify both ends of each port map.
P = nx.petersen_graph()
ports = sorted(P[0])
L = P.copy()
L.remove_node(0)
radii = (1, 1, 2, 3)

def expand(skeleton):
    G = nx.Graph()
    for v in skeleton:
        G.add_edges_from(((v, x), (v, y)) for x, y in L.edges)
    for u, v in skeleton.edges:
        i = sorted(skeleton[u]).index(v)
        j = sorted(skeleton[v]).index(u)
        G.add_edge((u, ports[i]), (v, ports[j]))
    return nx.convert_node_labels_to_integers(G, ordering="sorted")

def intact_witness(G):
    D = dict(nx.all_pairs_shortest_path_length(G))
    clauses = []
    def var(v, c):
        return 4*v + c + 1
    for v in G:
        clauses.append([var(v, c) for c in range(4)])
        clauses.extend([-var(v, a), -var(v, b)] for a, b in combinations(range(4), 2))
    for u, v in combinations(G, 2):
        for c, r in enumerate(radii):
            if D[u][v] <= r:
                clauses.append([-var(u, c), -var(v, c)])
    with Solver(name="g3", bootstrap_with=clauses) as s:
        if not s.solve():
            return None
        model = set(s.get_model())
    col = [next(c for c in range(4) if var(v, c) in model) for v in range(len(G))]
    mins = [min((D[u][v] for u, v in combinations(G, 2) if col[u] == col[v] == c),
                default=float("inf")) for c in range(4)]
    assert all(d > r for d, r in zip(mins, radii))
    return "".join(map(str, col)), mins

for name, sk in [("K4", nx.complete_graph(4)), ("prism", nx.circular_ladder_graph(3)), ("Petersen", P)]:
    G = expand(sk)
    assert nx.is_connected(G) and all(d == 3 for _, d in G.degree())
    w = intact_witness(G)
    print("homogeneous control", name, len(G), w, flush=True)
    if w is None:
        print("candidate graph6", g6(G), flush=True)

# Regenerate the small base pool without assuming prior session files exist.
# Fallback: generate connected cubic pseudographs inductively. A loop or
# double edge reduces by two vertices; in a simple graph delete a nonbridge
# edge and suppress its two ends. These are precisely the inverse moves below.
def fallback_bases():
    prev = [((0, 1),)*3, ((0, 0), (0, 1), (1, 1))]
    out = []
    for n in range(4, 15, 2):
        x, y = n-2, n-1
        buckets = defaultdict(list)
        cur = []
        simple_codes = []

        def register(edges):
            edges = tuple(sorted((min(a,b), max(a,b)) for a,b in edges))
            counts = Counter(edges)
            h = nx.Graph()
            h.add_nodes_from(range(n))
            h.add_edges_from((a, b, {"m": m}) for (a,b),m in counts.items())
            pre = {}
            for v, ds in nx.all_pairs_shortest_path_length(h):
                shells = Counter(ds.values())
                pre[v] = hash((tuple(shells[i] for i in range(len(shells))),
                               h.has_edge(v,v), tuple(sorted(e["m"] for e in h[v].values()))))
            tag = {v: hash((pre[v], tuple(sorted((e["m"], pre[u]) for u,e in h[v].items()))))
                   for v in h}
            nx.set_node_attributes(h, tag, "tag")
            key = tuple(sorted(tag.values()))
            for old in buckets[key]:
                if GraphMatcher(h, old, node_match=lambda a,b: a["tag"] == b["tag"],
                                edge_match=lambda a,b: a["m"] == b["m"]).is_isomorphic():
                    return
            buckets[key].append(h)
            cur.append(edges)
            if len(counts) == len(edges) and all(a != b for a,b in edges):
                simple_codes.append(g6(h))

        for E in prev:
            if n < 14:
                for a,b in set(E):
                    rest = list(E)
                    rest.remove((a,b))
                    register(rest + [(a,x), (x,b), (x,y), (y,y)])
                    register(rest + [(a,x), (x,y), (x,y), (y,b)])
            if any(a == b for a,b in E) or len(E)-len(set(E)) > 2:
                continue
            seen = set()
            for i,j in combinations(range(len(E)), 2):
                pair = E[i], E[j]
                if pair in seen:
                    continue
                seen.add(pair)
                rest = [e for k,e in enumerate(E) if k != i and k != j]
                if len(set(rest)) != len(rest):
                    continue
                (a,b),(c,d) = pair
                register(rest + [(a,x), (b,x), (c,y), (d,y), (x,y)])
        prev = cur
        out.extend(sorted(simple_codes))
        print("generated", n, len(simple_codes), flush=True)
    return out

geng = shutil.which("geng") or shutil.which("nauty-geng")
if geng:
    codes = [line.decode() for n in range(4,15,2)
             for line in subprocess.check_output([geng, "-cq", "-d3", "-D3", str(n)]).splitlines()]
else:
    codes = fallback_bases()

expected = {4:1, 6:2, 8:5, 10:19, 12:85, 14:509}
assert Counter(ord(s[0])-63 for s in codes) == expected

rim = nx.cycle_graph(16)
rim.add_edges_from([(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)])
rows = ["13524", "02345", "01345", "01425", "01235", "01234"]
pent = nx.Graph()
pent.add_nodes_from(range(30))
for v,row in enumerate(rows):
    for i,w in enumerate(map(int,row)):
        pent.add_edge(5*v+i, 5*v+(i+1)%5)
        pent.add_edge(5*v+i, 5*w+rows[w].index(str(v)))
codes.extend([g6(rim), g6(pent)])

# Root orbits remove only isomorphic lobes. All six port orders must still
# be allowed later. Store representatives and multiplicities separately.
pool = []
stats = defaultdict(lambda: [0,0,0])
for code in codes:
    h = nx.from_graph6_bytes(code.encode())
    cuts = set(nx.articulation_points(h))
    eligible = [v for v in h if v not in cuts and
                not any(h.has_edge(a,b) for a,b in combinations(h[v],2))]
    images = {v:{v} for v in eligible}
    if len(eligible) > 1:
        for f in GraphMatcher(h,h).isomorphisms_iter():
            for v in eligible:
                images[v].add(f[v])
    reps = [(v,len(images[v])) for v in eligible if v == min(images[v])]
    assert sum(m for _,m in reps) == len(eligible)
    pool.append([code,reps])
    t = stats[len(h)]
    t[0] += 1
    t[1] += len(eligible)
    t[2] += len(reps)

with gzip.open(work/"roots.json.gz", "wt", encoding="ascii") as f:
    json.dump(pool, f, separators=(",",":"))
print("order: [bases, connected deletions with independent ports, root orbits]")
print(dict(sorted(stats.items())))
print("saved", work/"roots.json.gz")
print("Order 30 currently includes only the explicitly supplied pentagon representative.")
```
