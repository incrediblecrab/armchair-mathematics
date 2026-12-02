```python
from pathlib import Path
from importlib import metadata, util
from ctypes.util import find_library
from shutil import which
import networkx as nx
import re

# Check installed package manifests for a bundled census, without walking
# other users' directories or contacting a network service.
pat = re.compile(r"snark|oddness|(?:^|/)(?:geng|genreg|labelg|shortg)(?:$|\.)|"
                 r"\.(?:g6|s6|scd|graph6|sparse6)(?:\.(?:gz|bz2|xz))?$|"
                 r"(?:cubic|graph).{0,30}census|census.{0,30}(?:cubic|graph)", re.I)
hits = []
for dist in metadata.distributions():
    for item in dist.files or ():
        if pat.search(str(item)):
            hits.append((dist.metadata["Name"], str(dist.locate_file(item))))
print("Installed census/data candidates:", len(hits))
for hit in sorted(hits)[:100]:
    print(*hit)
print("Libraries:", {s: find_library(s) for s in ("nauty", "bliss", "igraph")})
print("Other local backends:", {s: util.find_spec(s) is not None
                                for s in ("rdkit", "sage", "graph_tool")})
print("Other executables:", {s: which(s) for s in
                             ("geng-uniq", "genbg", "plantri", "gentreeg", "gap", "sage")})

# Reusable exact CNF solver. Independent verification uses graph walks and
# bipartiteness, not the BFS conflict list that generated the clauses.
source = r'''
from itertools import combinations
from collections import defaultdict, deque
import networkx as nx
from pysat.solvers import Glucose4

R = (1, 1, 2, 3)

def g6(g):
    return nx.to_graph6_bytes(g, header=False).decode().strip()

def cnf(g):
    n = len(g)
    assert set(g) == set(range(n))
    out = []
    for u in range(n):
        vs = [4*u+i+1 for i in range(4)]
        out.append(vs)
        out.extend([-a, -b] for a, b in combinations(vs, 2))
        d = nx.single_source_shortest_path_length(g, u, cutoff=3)
        for v in sorted(d):
            if v > u:
                out.extend([-(4*u+i+1), -(4*v+i+1)] for i in range(4) if d[v] <= R[i])
    return out

def verify(g, word):
    assert len(word) == len(g) and set(word) <= set("ABCD")
    for u in g:
        reach = {u}
        for _ in range(R["ABCD".index(word[u])]):
            reach |= {v for w in reach for v in g[w]}
        assert all(word[v] != word[u] for v in reach - {u})
    low = [v for v in g if word[v] in "AB"]
    assert nx.is_bipartite(g.subgraph(low))

def check_rup(base, proof):
    # Deletions can be ignored: keeping previously proved clauses is sound.
    db = []
    occ = defaultdict(list)
    units = []
    def add(cl):
        k = len(db)
        db.append(tuple(cl))
        for lit in cl:
            occ[lit].append(k)
        if len(cl) == 1:
            units.append(cl[0])
    for cl in base:
        add(cl)
    count = 0
    for line in proof:
        fields = line.split()
        if not fields or fields[0] == "d":
            continue
        nums = list(map(int, fields))
        assert nums[-1] == 0 and 0 not in nums[:-1]
        cl = nums[:-1]
        q = deque(units + [-x for x in cl])
        true = set()
        conflict = False
        while q and not conflict:
            x = q.popleft()
            if -x in true:
                conflict = True
                break
            if x in true:
                continue
            true.add(x)
            for k in occ[-x]:
                c = db[k]
                if any(y in true for y in c):
                    continue
                rem = [y for y in c if -y not in true]
                if not rem:
                    conflict = True
                    break
                if len(rem) == 1:
                    q.append(rem[0])
        assert conflict, ("not RUP", count+1, cl)
        count += 1
        if not cl:
            return count
        add(cl)
    raise AssertionError("no checked empty clause")

def test(g):
    assert nx.is_connected(g) and not g.is_directed() and not g.is_multigraph()
    assert nx.number_of_selfloops(g) == 0 and max(dict(g.degree()).values()) <= 3
    F = cnf(g)
    with Glucose4(bootstrap_with=F) as s:
        if s.solve():
            model = set(s.get_model())
            classes = [[i for i in range(4) if 4*u+i+1 in model] for u in range(len(g))]
            assert all(len(c) == 1 for c in classes)
            word = "".join("ABCD"[c[0]] for c in classes)
            verify(g, word)
            return word
    with Glucose4(bootstrap_with=F, with_proof=True) as s:
        assert not s.solve()
        proof = s.get_proof()
    k = check_rup(F, proof)
    return {"graph6": g6(g), "clauses": len(F), "checked_additions": k, "proof": proof}
'''
work = Path("four_odd_work")
work.mkdir(exist_ok=True)
module = work / "exact.py"
if module.exists():
    assert module.read_text() == source
else:
    module.write_text(source)
import sys
sys.path.insert(0, str(work.resolve()))
from exact import test
p = test(nx.petersen_graph())
print("Excluded Petersen control:", {k: v for k, v in p.items() if k != "proof"})
```

