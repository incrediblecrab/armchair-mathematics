```python
from itertools import combinations, product
from collections import Counter
from pathlib import Path
import shutil
import sysconfig
import networkx as nx
from pysat.solvers import Solver

# Look for a public, offline named-graph implementation, including constructors
# stored inside larger source files rather than in files named after the graph.
print("public tools", {x: shutil.which(x) for x in
      ("genspecialg", "nauty-genspecialg", "Rscript", "kpsewhich", "gap", "mathics", "dpkg-query")})
for root in (Path("/usr/include"), Path("/usr/share/texlive/texmf-dist/tex/latex"),
             Path("/usr/share/nauty"), Path("/usr/share/gap/pkg"),
             Path(sysconfig.get_paths()["purelib"])):
    if not root.is_dir():
        continue
    for p in root.rglob("*"):
        if (p.suffix.lower() not in (".h", ".c", ".py", ".sty", ".nr", ".g", ".gi", ".m")
            or not p.is_file() or p.stat().st_size > 12_000_000):
            continue
        data = p.read_bytes()
        if b"watkins" in data.lower() and b"snark" in data.lower():
            lines = data.decode(errors="replace").splitlines()
            print("constructor lead", p, [(i+1, s[:200]) for i,s in enumerate(lines)
                  if "watkins" in s.lower()][:12], flush=True)

# Test the proposed joins from the Blanusa side against *all* possible
# opposite signatures. This does not assume that one common tuple glues.
# At port i, D_i is the set of forbidden induced colors on the two opposite
# internal edges. It suffices to cover all size-two supersets excluding c_i.
def universal(E, ports, j, h):
    G = nx.Graph(E)
    G.remove_nodes_from([0,15])
    pend = [(p,18+i) for i,p in enumerate(ports)]
    G.add_edges_from(pend)
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    index = {e:i for i,e in enumerate(edges)}
    k = j+h
    def var(e,c):
        return 1+k*index[tuple(sorted(e))]+c
    def y(i,c):
        return 1+i*h+c-j
    C = []
    for e in edges:
        row = [var(e,c) for c in range(k)]
        C.append(row)
        C.extend([-a,-b] for a,b in combinations(row,2))
    for e,f in combinations(edges,2):
        adj = bool(set(e)&set(f))
        if adj or any(G.has_edge(a,b) for a in e for b in f):
            C.extend([-var(e,c),-var(f,c)] for c in range(0 if adj else j,k))
    internal = [[e for e in edges if p in e and e != pend[i]] for i,p in enumerate(ports)]
    assert all(len(es)==2 for es in internal)
    def canon(t):
        ms = [{},{}]
        out = []
        for c in t:
            m = ms[c>=j]
            out.append(m.setdefault(c,(j if c>=j else 0)+len(m)))
        return tuple(out)
    reps = sorted({canon(t) for t in product(range(k),repeat=4)})
    covers = 0
    misses = []
    largest = 0
    with Solver(name='g4', bootstrap_with=C) as inner:
        for t in reps:
            base = [var(e,c) for e,c in zip(pend,t)]
            choices = [[c for c in range(j,k) if c!=t[i]] for i in range(4)]
            with Solver(name='g4') as outer:
                for i,cs in enumerate(choices):
                    row = [y(i,c) for c in cs]
                    outer.add_clause(row)
                    for a in row:
                        outer.add_clause([b for b in row if b!=a])
                    for abc in combinations(row,3):
                        outer.add_clause([-a for a in abc])
                count = 0
                while outer.solve():
                    Dmodel = set(outer.get_model())
                    D = [[c for c in cs if y(i,c) in Dmodel] for i,cs in enumerate(choices)]
                    assert all(len(ds)==2 for ds in D)
                    assumptions = base + [-var(e,c) for i in range(4) for e in internal[i] for c in D[i]]
                    if not inner.solve(assumptions=assumptions):
                        misses.append((t,D))
                        break
                    positive = set(inner.get_model())
                    col = {e: next(c for c in range(k) if var(e,c) in positive) for e in edges}
                    for c in range(k):
                        ec = [e for e in edges if col[e]==c]
                        vertices = {v for e in ec for v in e}
                        assert len(vertices)==2*len(ec)
                        if c>=j:
                            assert G.subgraph(vertices).number_of_edges()==len(ec)
                    assert all(col[e]==c for e,c in zip(pend,t))
                    assert all(col[e] not in D[i] for i in range(4) for e in internal[i])
                    outer.add_clause([y(i,col[e]) for i in range(4) for e in internal[i] if col[e]>=j])
                    count += 1
                covers += count
                largest = max(largest,count)
    print("palette", (j,h), "port tuple orbits",len(reps),"fully covered",len(reps)-len(misses),
          "verified covering colorings",covers,"max per tuple",largest,
          "first uncovered signatures",misses[:3], flush=True)

E1 = [(0,15),(0,16),(0,17),(1,6),(1,14),(1,17),(2,5),(2,13),(2,17),
      (3,4),(3,11),(3,16),(4,12),(4,15),(5,6),(5,16),(6,15),(7,10),
      (7,13),(7,14),(8,9),(8,12),(8,14),(9,11),(9,13),(10,11),(10,12)]
E2 = [(0,15),(0,16),(0,17),(1,6),(1,14),(1,17),(2,6),(2,13),(2,16),
      (3,5),(3,12),(3,17),(4,5),(4,11),(4,16),(5,15),(6,15),(7,10),
      (7,13),(7,14),(8,9),(8,12),(8,14),(9,11),(9,13),(10,11),(10,12)]
for E,ports in ((E1,[16,17,4,6]),(E2,[16,17,5,6])):
    print("cut",ports,flush=True)
    for j,h in ((2,4),(1,7)):
        universal(E,ports,j,h)
```
