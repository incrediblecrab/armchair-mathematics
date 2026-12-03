```python
from pathlib import Path
from itertools import combinations
from zipfile import ZipFile
from time import monotonic
import os
import re
import networkx as nx
from pysat.card import CardEnc
from pysat.solvers import Solver

def target(name):
    s = name.lower().replace("\\", "/")
    return ("palt" in s and "cmon" in s and "ref" in s
            and re.search(r"(?<!\d)17(?!\d)", s)
            and "kissat_output" not in s)

def graph6_records(data):
    return re.findall(rb"(?<![?-~])P[?-~]{23}(?![?-~])",
                      data.replace(b">>graph6<<", b""))

found = []
for directory, dirs, files in os.walk(".", followlinks=False):
    root = Path(directory)
    dirs[:] = [d for d in dirs if not d.startswith(".") and
               not (root / d).is_symlink() and
               (root != Path(".") or any(w in d.lower() for w in
                ("ram", "supp", "parsed", "graph", "data", "palt", "ref", "file")))]
    for name in files:
        p = root / name
        if p.is_symlink():
            continue
        if target(str(p)) and p.stat().st_size < 65536:
            found.extend((str(p), g.decode()) for g in graph6_records(p.read_bytes()))
        elif p.suffix.lower() == ".zip" and any(w in name.lower() for w in ("ram", "supp", "ref")):
            with ZipFile(p) as z:
                for f in z.infolist():
                    if target(f.filename) and f.file_size < 65536:
                        found.extend((f"{p}:{f.filename}", g.decode())
                                     for g in graph6_records(z.read(f)))
print("Local supplement matches (blue graph6):", found, flush=True)

if not found:
    # Without the labeled seed, test whether the K4 filter alone rejects
    # every six-set on EVERY admissible base. UNSAT includes the Table 8 base.
    V = range(17)
    pairs = list(combinations(V, 2))
    edge = {e: k for k, e in enumerate(pairs, 1)}
    mark = [137+i for i in V]
    clauses = []
    def var(i, j):
        return edge[min(i,j), max(i,j)]
    for a,b,c,d,e in combinations(V, 5):
        for path in ((a,e,b,d,c), (e,a,d,b,c)):
            clauses.append([var(i,j) for i,j in zip(path, path[1:])])
        clauses.append([-var(i,j) for i,j in ((a,b),(b,c),(c,d),(d,e),(e,a))])
    assert len(clauses) == 3*6188
    for q in combinations(V, 4):
        edges = [edge[p] for p in combinations(q, 2)]
        for i,j in combinations(q, 2):
            clauses.append([-mark[i], -mark[j], *edges])
    clauses.extend(CardEnc.equals(mark, bound=6, top_id=153).clauses)
    start = monotonic()
    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        answer = None
        while answer is None and monotonic()-start < 155:
            s.conf_budget(4000)
            answer = s.solve_limited()
        print("Exists (admissible labeled K17, K4-safe six-set):",
              answer, "conflicts:", s.accum_stats()["conflicts"], flush=True)
        if answer:
            positive = {x for x in s.get_model() if x > 0}
            blue = nx.Graph()
            blue.add_nodes_from(V)
            blue.add_edges_from(p for p in pairs if edge[p] in positive)
            S = {i for i in V if mark[i] in positive}
            assert len(S) == 6
            assert not any(len(S.intersection(q)) >= 2 and
                           not any(blue.has_edge(*p) for p in combinations(q,2))
                           for q in combinations(V,4))
            print("SAT-generated base, NOT identified as the supplement:",
                  nx.to_graph6_bytes(blue, header=False).decode().strip(),
                  "K4-safe labels:", sorted(S))
```
