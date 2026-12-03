```python
from pathlib import Path
from itertools import combinations, pairwise
import os, re, tarfile, zipfile
import networkx as nx
from pysat.card import ITotalizer
from pysat.solvers import Solver

V = range(21)
edges = list(combinations(V, 2))
idx = {e: i for i, e in enumerate(edges, 1)}
def var(i, j):
    return idx[min(i, j), max(i, j)]

sources = {}
near = []
def inspect(name, read):
    parts = re.split(r"[/\\]", name.lower())
    for marker in ("parsed_graphs", "kissat_output"):
        if marker in parts:
            parts = parts[parts.index(marker) + 1:]
            break
    tokens = set(re.findall(r"[a-z]+|\d+", "/".join(parts)))
    if not {"palt", "k", "7", "4"} <= tokens or ("dih" in tokens and "ref" not in tokens):
        return
    near.append(name)
    data = read()
    for line in data.splitlines():
        g = line.strip().removeprefix(b">>graph6<<")
        if re.fullmatch(rb"T[?-~]{35}", g):
            sources.setdefault(g, []).append(name)
    if re.search(rb"(?m)^s SATISFIABLE\s*$", data):
        lits = [int(x) for line in data.splitlines() if line.startswith(b"v ")
                for x in line.split()[1:] if int(x)]
        if {abs(x) for x in lits} == set(range(1, 211)) and len(lits) == 210:
            G = nx.empty_graph(21)
            G.add_edges_from(edges[x-1] for x in lits if x > 0)
            g = nx.to_graph6_bytes(G, header=False).strip()
            sources.setdefault(g, []).append(name)

def inspect_file(p):
    if p.is_symlink() or not p.is_file():
        return
    s = str(p)
    if s.lower().endswith(".zip"):
        with zipfile.ZipFile(p) as z:
            for m in z.infolist():
                if not m.is_dir() and m.file_size < 2_000_000:
                    inspect(s + "/" + m.filename, lambda: z.read(m))
    elif s.lower().endswith((".tar", ".tar.gz", ".tgz", ".tar.xz")):
        with tarfile.open(p) as t:
            for m in t:
                if m.isfile() and m.size < 2_000_000:
                    inspect(s + "/" + m.name, lambda: t.extractfile(m).read())
    elif p.stat().st_size < 2_000_000:
        inspect(s, p.read_bytes)

task_name = re.compile(r"ramsey|ram[-_]num|ref[-_]dih|supplem|palt|parsed_graphs|kissat_output|^(data|files|inputs?|attachments?|ref)$", re.I)
for p in Path(".").iterdir():
    if p.is_symlink():
        continue
    if p.is_dir() and task_name.search(p.name):
        for root, dirs, names in os.walk(p):
            dirs[:] = [d for d in dirs if not d.startswith(".")]
            for name in names:
                inspect_file(Path(root) / name)
    elif p.is_file() and (task_name.search(p.name) or p.suffix.lower() == ".g6"):
        inspect_file(p)

def counts(blue):
    def red(i, j):
        return (i, j) not in blue
    f = r = c4 = k4 = 0
    for a,b,c,d,e,f1,g in combinations(V, 7):
        f += red(a,g) and red(b,g) and red(b,f1) and red(c,f1) and red(c,e) and red(d,e)
        r += red(a,g) and red(a,f1) and red(b,f1) and red(b,e) and red(c,e) and red(c,d)
    for i,j,k,l in combinations(V, 4):
        if {(i,j), (j,k), (k,l), (i,l)} <= blue:
            c4 += 1
            k4 += (i,k) in blue and (j,l) in blue
    return f, r, c4, k4

valid = []
for g, names in sources.items():
    G = nx.from_graph6_bytes(g)
    B = {e for e in edges if G.has_edge(*e)}
    cs = counts(B)
    print("SOURCE", names, "graph6", repr(g.decode()), "blue edges", len(B),
          "(forward, reflected, cycle, clique)", cs, flush=True)
    if cs[0] == cs[1] == cs[3] == 0:
        valid.append((g, B))

if len(valid) != 1:
    print("No uniquely identified published seed; budgets NOT tested.",
          "Matching local entries:", near[:20])
else:
    g, B = valid[0]
    originally_red = [idx[e] for e in edges if e not in B]
    with ITotalizer(lits=originally_red, ubound=2, top_id=210) as tot, \
         Solver(name="g4", bootstrap_with=tot.cnf.clauses) as sat:
        for i,j,k,l in combinations(V, 4):
            sat.add_clause([-var(i,j), -var(j,k), -var(k,l), -var(i,l)])
        for xs in combinations(V, 7):
            for order in ((0,6,1,5,2,4,3), (6,0,5,1,4,2,3)):
                sat.add_clause([var(xs[i], xs[j]) for i,j in pairwise(order)])
        for budget in (0, 1, 2):
            ok = sat.solve(assumptions=[-tot.rhs[budget]])
            print("red-to-blue budget", budget, "SAT" if ok else "UNSAT", flush=True)
            if ok:
                pos = set(sat.get_model())
                final = {e for e in edges if idx[e] in pos}
                cs = counts(final)
                assert cs[:3] == (0,0,0) and len(final - B) <= budget
                print("red-to-blue", sorted(final - B), "blue-to-red", sorted(B - final))
                print("final blue mask, lex pairs from bit 0:",
                      hex(sum(1 << (idx[e]-1) for e in final)))
                print("independent counts (forward, reflected, cycle, clique)", cs)
                break
```
