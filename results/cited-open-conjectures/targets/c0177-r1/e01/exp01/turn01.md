```python
from itertools import combinations
from collections import Counter
import base64, importlib.util, shutil, subprocess, zlib
import networkx as nx
from pysat.solvers import Glucose3

limits = (1, 1, 2, 3)
def edges(g):
    return sorted(tuple(sorted(e)) for e in g.edges())

def snarks():
    p = nx.petersen_graph()
    by_type = {}
    for (a,b),(c,d) in combinations(edges(p), 2):
        if len({a,b,c,d}) != 4:
            continue
        t = sum(p.has_edge(i,j) for i in (a,b) for j in (c,d))
        if t in by_type:
            continue
        g = p.copy()
        g.remove_edges_from([(a,b),(c,d)])
        h = p.copy()
        h.remove_nodes_from([0,1])
        g.update(nx.relabel_nodes(h, lambda v: v+10))
        for endpoints, old in [((a,b),0), ((c,d),1)]:
            ports = sorted(set(p[old]) - {0,1})
            g.add_edges_from((u,v+10) for u,v in zip(endpoints, ports))
        by_type[t] = nx.convert_node_labels_to_integers(g, ordering="sorted")
    assert set(by_type) == {0,1}
    assert not nx.is_isomorphic(by_type[0], by_type[1])
    return by_type

def orbit_reps(g):
    unseen = set(edges(g))
    aut = list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    while unseen:
        u,v = min(unseen)
        orbit = {tuple(sorted((m[u],m[v]))) for m in aut}
        assert orbit <= unseen
        unseen -= orbit
        yield (u,v), len(orbit)

def checked_proof(cnf, proof):
    db = [tuple(c) for c in cnf]
    kept = []
    for line in list(proof) + ["0"]:
        if line.startswith("d"):
            continue
        row = list(map(int,line.split()))
        assert row[-1] == 0
        c = tuple(row[:-1])
        true = {-x for x in c}
        contradiction = any(-x in true for x in true)
        while not contradiction:
            old = len(true)
            for clause in db:
                if any(x in true for x in clause):
                    continue
                left = [x for x in clause if -x not in true]
                if not left:
                    contradiction = True
                    break
                if len(left) == 1:
                    true.add(left[0])
            if len(true) == old:
                break
        assert contradiction, ("non-RUP clause", c)
        kept.append(line)
        if not c:
            return base64.b85encode(zlib.compress("\n".join(kept).encode())).decode()
        db.append(c)
    raise AssertionError("no empty clause")

def test(g, edge):
    n = len(g)
    h = g.copy()
    h.remove_edge(*edge)
    h.add_edges_from((u,n) for u in edge)
    dist = dict(nx.all_pairs_shortest_path_length(h))
    def var(v,k): return 4*v+k+1
    cnf = [[var(n,0)]]
    for v in range(n+1):
        row = [var(v,k) for k in range(4)]
        cnf.append(row)
        cnf.extend([-a,-b] for a,b in combinations(row,2))
    for a,b in combinations(range(n+1),2):
        for k,r in enumerate(limits):
            if dist[a][b] <= r:
                cnf.append([-var(a,k),-var(b,k)])
    with Glucose3(bootstrap_with=cnf, with_proof=True) as s:
        if not s.solve():
            packed = checked_proof(cnf,s.get_proof())
            print("CHECKED PINNED UNSAT", "base", edges(g), "subdivide", edge,
                  "root", n, "RUP text zlib/base85", packed, flush=True)
            raise SystemExit
        pos = set(x for x in s.get_model() if x>0)
    colors = [next(k for k in range(4) if var(v,k) in pos) for v in range(n+1)]
    assert colors[n] == 0
    for k,r in enumerate(limits):
        for a,b in combinations([v for v in range(n+1) if colors[v]==k],2):
            assert nx.shortest_path_length(h,a,b) > r
    return "".join("AB23"[k] for k in colors)

def run(graphs, show=False):
    totals = Counter()
    for g in graphs:
        assert set(g) == set(range(len(g))) and nx.is_connected(g)
        assert not g.is_multigraph() and not nx.number_of_selfloops(g)
        assert all(d==3 for _,d in g.degree())
        totals["bases"] += 1
        covered = 0
        witnesses = []
        for edge,size in orbit_reps(g):
            witness = test(g,edge)
            witnesses.append((edge,size,witness))
            covered += size
        assert covered == g.number_of_edges()
        totals["orbits_SAT"] += len(witnesses)
        totals["edges_covered"] += covered
        if show:
            print("base",edges(g),"representative/orbit size/verified colouring",witnesses)
    return dict(totals)

for t,g in sorted(snarks().items()):
    print("Petersen dot product; cross-edges between removed edges =",t,run([g],True),flush=True)

geng = shutil.which("nauty-geng") or shutil.which("geng")
if geng:
    for n,expected in [(4,1),(6,2),(8,5),(10,19),(12,85),(14,509)]:
        raw = subprocess.check_output([geng,"-q","-c","-d3","-D3",str(n)])
        graphs = [nx.from_graph6_bytes(s) for s in raw.splitlines() if s]
        assert len(graphs)==expected
        print("order",n,run(graphs),flush=True)
else:
    atlas = nx.graph_atlas_g()
    for n in (4,6):
        gs = [g for g in atlas if len(g)==n and nx.is_connected(g) and all(d==3 for _,d in g.degree())]
        print("atlas order",n,run(gs),flush=True)
    print("Remaining orders: 8, 10, 12, 14. Local enumeration tools:",
          {x:shutil.which(x) for x in ("g++","c++","gcc","genreg","shortg","nauty-shortg")},
          {x:importlib.util.find_spec(x) is not None for x in ("igraph","pynauty","sage")})
```
