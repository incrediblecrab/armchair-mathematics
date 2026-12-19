```python
from pathlib import Path
from itertools import combinations, permutations
from collections import Counter
import importlib.util
import shutil
import subprocess
import tempfile
import networkx as nx
from pysat.solvers import Solver

work = Path(tempfile.mkdtemp(prefix="petersen-mix-", dir=".")).resolve()
print("WORK", work, flush=True)
print("tools", {s: shutil.which(s) for s in
                ("nauty-geng", "geng", "genreg", "g++", "clang++")})
print("packages", {s: importlib.util.find_spec(s) is not None
                   for s in ("igraph", "pynauty", "rdkit")}, flush=True)

helper = '''
from itertools import combinations
import networkx as nx
from pysat.solvers import Solver

P = nx.petersen_graph()
N = [tuple(sorted(P[v])) for v in range(10)]
R = (1, 1, 2, 3)

def controls():
    g = nx.Graph()
    for off, edges in [(0, "02 03 04 12 13 16 45 56"),
                       (7, "02 03 04 14 15 16 23 56")]:
        g.add_edges_from((off + int(a), off + int(b)) for a,b in edges.split())
    cut = list(zip((2,3,4,5,6), (9,10,12,11,13)))
    g.add_edges_from(cut)
    h = nx.from_graph6_bytes(b"Qhe@G?????_H?G@WAGOD_AC`?K?")
    return [(g, cut), (h, [(5,13),(1,17),(6,15),(3,14),(4,16)])]

def deletion(g, v):
    ports = tuple(sorted(g[v]))
    h = g.copy()
    h.remove_node(v)
    return h, ports

def expand(layout):
    g = nx.Graph()
    p = {}
    for i in range(10):
        if i not in layout:
            g.add_node((i,0))
            p[i] = [(i,0)] * 3
        else:
            h, ports = layout[i]
            g.add_nodes_from((i,v) for v in h)
            g.add_edges_from(((i,u),(i,v)) for u,v in h.edges)
            p[i] = [(i,v) for v in ports]
    cut = []
    for i,j in P.edges:
        e = (p[i][N[i].index(j)], p[j][N[j].index(i)])
        g.add_edge(*e)
        if i in layout or j in layout:
            cut.append(e)
    assert nx.is_connected(g) and all(d == 3 for _,d in g.degree())
    return g, cut

def packing(g, avoid_d=()):
    vs = list(g)
    ix = {v:i for i,v in enumerate(vs)}
    def lit(v,c):
        return 4*ix[v]+c+1
    cnf = []
    for v in vs:
        a = [lit(v,c) for c in range(4)]
        cnf.append(a)
        cnf.extend([-x,-y] for x,y in combinations(a,2))
    for v,ds in nx.all_pairs_shortest_path_length(g,cutoff=3):
        for w,d in ds.items():
            if ix[w] > ix[v]:
                cnf.extend([-lit(v,c),-lit(w,c)] for c,r in enumerate(R) if d <= r)
    with Solver(name='g3', bootstrap_with=cnf) as s:
        if not s.solve(assumptions=[-lit(v,3) for v in set(avoid_d)]):
            return None
        m = set(s.get_model())
    col = {v:next(c for c in range(4) if lit(v,c) in m) for v in vs}
    # Independent witness check using expanding neighbourhoods in the assembled graph.
    for c,r in enumerate(R):
        cls = {v for v in vs if col[v] == c}
        for v in cls:
            ball = {v}
            for _ in range(r):
                ball |= {y for x in ball for y in g[x]}
            assert ball & cls == {v}
    assert all(col[v] != 3 for v in avoid_d)
    return col
'''
(work / "mix.py").write_text(helper)
exec(compile(helper, "mix.py", "exec"))

# Petersen negative control, independently of SAT: its diameter is two, so
# each high class is empty or a singleton. Test every ordered disjoint pair.
assert nx.diameter(P) == 2 and packing(P) is None
q = [()] + [(v,) for v in P]
pairs = [(c,d) for c in q for d in q if set(c).isdisjoint(d)]
bip = sum(nx.is_bipartite(P.subgraph(set(P)-set(c)-set(d))) for c,d in pairs)
print("Petersen: admissible ordered high pairs, bipartite remainders", len(pairs), bip)
assert bip == 0

sources = [(f"atlas-{i}",g) for i,g in enumerate(nx.graph_atlas_g())
           if len(g) and nx.is_connected(g) and all(d == 3 for _,d in g.degree())]
sources.append(("Petersen", P))
for g,cut in controls():
    assert nx.is_connected(g) and all(d == 3 for _,d in g.degree())
    assert all(g.has_edge(*e) for e in cut)
    ends = set().union(*(set(e) for e in cut))
    assert packing(g) is not None and packing(g,ends) is None
    sources.append((f"control-{len(g)}",g))

for name,g in sources:
    stats = Counter()
    for v in sorted(g):
        h,p = deletion(g,v)
        if not nx.is_connected(h):
            stats["disconnected deletions"] += 1
            continue
        for perm in permutations(p):
            x,cut = expand({0:(h,perm)})
            ends = set().union(*(set(e) for e in cut))
            if packing(x,ends) is not None:
                stats["D-free cut"] += 1
            elif packing(x) is not None:
                stats["requires D on cut"] += 1
            else:
                print("CANDIDATE", name, v, perm, "edges", sorted(x.edges()), flush=True)
                raise SystemExit
    print("one expansion", name, dict(stats), flush=True)

# Acquire the complete source census locally if nauty is installed. Preserve
# the graph6 lists so the profile calculation need not regenerate them.
geng = shutil.which("nauty-geng") or shutil.which("geng")
if geng:
    for n,expected in zip(range(4,17,2),(1,2,5,19,85,509,4060)):
        try:
            r = subprocess.run([geng,"-cq","-d3","-D3",str(n)], capture_output=True,
                               check=True, timeout=100 if n == 16 else 30)
        except subprocess.TimeoutExpired:
            print("census generation timed out at", n, flush=True)
            break
        rows = r.stdout.splitlines()
        assert len(rows) == expected, (n,len(rows),r.stderr)
        (work / f"cubic{n}.g6").write_bytes(r.stdout)
        print("cubic census", n, len(rows), flush=True)
```
