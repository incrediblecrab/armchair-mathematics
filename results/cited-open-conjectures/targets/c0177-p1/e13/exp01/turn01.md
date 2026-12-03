```python
from pathlib import Path
from tempfile import mkdtemp
from importlib.util import find_spec
from shutil import which
import sys

print("Executables:", {s: which(s) for s in
      ("geng", "nauty-geng", "genreg", "shortg", "nauty-shortg", "g++", "clang++")})
print("Modules:", {s: find_spec(s) is not None for s in
      ("pynauty", "igraph", "pysat", "numba")})
assets = sorted(str(p) for p in Path.cwd().glob("**/*")
                if p.is_file() and len(p.relative_to(Path.cwd()).parts) <= 3
                and (p.suffix in {".g6", ".s6", ".npz", ".pkl", ".xz", ".gz"}
                     or any(k in p.name.lower() for k in ("petersen", "fragment", "cubic"))))
print("Local graph-data candidates:", len(assets), assets[:100])

work = Path(mkdtemp(prefix="petersen10_", dir=".")).resolve()
print("Work directory:", work)
(work / "reference.py").write_text(r'''
import itertools
import networkx as nx
from pysat.solvers import Solver

R = (1, 1, 2, 3)
records = [(a,b,d) for a,b,d in itertools.product(range(4),range(4),range(2))
           if a != b and (3 not in (a,b) or d == 1)]
assert len(records) == 18
index = {r:i for i,r in enumerate(records)}

def clauses(G):
    x = {(v,c):4*i+c+1 for i,v in enumerate(G) for c in range(4)}
    cnf = []
    for v in G:
        cnf.append([x[v,c] for c in range(4)])
        cnf.extend([-x[v,a],-x[v,b]] for a,b in itertools.combinations(range(4),2))
    for u in G:
        for v,dist in nx.single_source_shortest_path_length(G,u,cutoff=3).items():
            if x[u,0] < x[v,0]:
                cnf.extend([-x[u,c],-x[v,c]] for c,r in enumerate(R) if dist<=r)
    return x,cnf

def profile(F, ports):
    # Three distinct outside vertices, even when all inside ports are the bare vertex.
    G = F.copy()
    ghosts = [("outside",i) for i in range(3)]
    G.add_edges_from(zip(ports,ghosts))
    x,cnf = clauses(G)
    flags = [4*len(G)+1+i for i in range(3)]
    for p,f in zip(ports,flags):
        ds = [x[v,3] for v in [p,*G[p]]]
        cnf.append([-f,*ds])
        cnf.extend([-h,f] for h in ds)
    bits = 0
    with Solver(name="g4",bootstrap_with=cnf) as s:
        while s.solve():
            m = {l for l in s.get_model() if l>0}
            digits, block = [], set()
            for p,g,f in zip(ports,ghosts,flags):
                a = next(c for c in range(4) if x[p,c] in m)
                b = next(c for c in range(4) if x[g,c] in m)
                d = int(f in m)
                digits.append(index[a,b,d])
                block.update((-x[p,a],-x[g,b],-f if d else f))
            i,j,k = digits
            bit = 1 << (324*i+18*j+k)
            assert not bits & bit
            bits |= bit
            s.add_clause(sorted(block))
    return bits

def deletion(G,v):
    ports = tuple(sorted(G[v]))
    F = G.copy()
    F.remove_node(v)
    return F,ports

def join_ok(r,t):
    a,b,d = r
    y,x,e = t
    return (a,b)==(x,y) and d+e-int(a==3)-int(b==3)<=1
''')
sys.path.insert(0,str(work))
import networkx as nx
from reference import profile, deletion, records, join_ok
import pickle
examples = {"bare": (nx.empty_graph(1),(0,0,0))}
for name,G in [("K4",nx.complete_graph(4)), ("K33",nx.complete_bipartite_graph(3,3)),
               ("prism",nx.circular_ladder_graph(3)), ("Petersen",nx.petersen_graph())]:
    examples[name] = deletion(G,0)
tables = {name:profile(F,p) for name,(F,p) in examples.items()}
with (work/"reference_tables.pkl").open("wb") as f:
    pickle.dump(tables,f)
print("Exact ordered boundary triples:", {k:t.bit_count() for k,t in tables.items()})
print("Compatible ordered join-record pairs:", sum(join_ok(r,t) for r in records for t in records))
print("Proper inclusions among control tables:",
      [(a,b) for a,A in tables.items() for b,B in tables.items() if A!=B and A&B==A])
```
