```python
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from random import Random
import json
import shutil
import subprocess
import tempfile

import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Solver

def plane_tree(k, shape):
    # Root 1 has ordered children 2,3,4. A split adds two ordered children.
    children = {1: [2, 3, 4], 2: [], 3: [], 4: []}
    queue = [2, 3, 4]
    for _ in range(5*k - 3):
        v = queue.pop(-1 if shape == "caterpillar" else 0)
        a = len(children) + 1
        children[v] = [a, a+1]
        children[a], children[a+1] = [], []
        queue.extend(children[v])
    def leaves(v):
        return [v] if not children[v] else [x for w in children[v] for x in leaves(w)]
    tree = nx.Graph((v, w) for v in children for w in children[v])
    order = leaves(1)
    assert nx.is_tree(tree) and len(order) == 5*k
    assert set(order) == {v for v in tree if tree.degree(v) == 1}
    return tree, order

def layouts(k):
    seen = set()
    seed = 0
    while len(seen) < 128:
        rng = Random(seed)
        groups = [list(range(g*k, (g+1)*k)) for g in range(5)]
        for group in groups:
            rng.shuffle(group)
        # Reordering whole pentagons does not change the labeled graph.
        key = tuple(sorted(zip(*groups)))
        if key not in seen:
            seen.add(key)
            yield seed, key
        seed += 1

@lru_cache(None)
def size_clauses(n, slack):
    lits = list(range(1, n+1))
    bound = n//2 + slack
    black = CardEnc.atmost(lits=lits, bound=bound, top_id=n, encoding=EncType.totalizer)
    white = CardEnc.atmost(lits=[-v for v in lits], bound=bound,
                           top_id=black.nv, encoding=EncType.totalizer)
    return black.clauses + white.clauses

def verify(G, B, slack):
    W = set(G) - B
    assert abs(len(B) - len(W)) <= 2*slack
    for side in (B, W):
        assert all(len(c) <= 2 for c in nx.connected_components(G.subgraph(side)))

def test():
    total = [0, 0, 0]  # exact, quasi-only, no quasi
    for k in (3, 5, 7):
        sample = list(layouts(k))
        for shape in ("caterpillar", "shallowest"):
            tree, order = plane_tree(k, shape)
            counts = [0, 0, 0]
            for seed, layout in sample:
                G = tree.copy()
                cycles = [tuple(order[i] for i in col) for col in layout]
                for cycle in cycles:
                    nx.add_cycle(G, cycle)
                n = len(G)
                assert n == 10*k-2 and set(G) == set(range(1, n+1))
                assert nx.number_of_selfloops(G) == 0 and all(d == 3 for _, d in G.degree())
                local = []
                for v in sorted(G):
                    for u, w in combinations(sorted(G[v]), 2):
                        local.extend(([u, v, w], [-u, -v, -w]))
                for slack in (0, 1):
                    clauses = local + size_clauses(n, slack)
                    with Solver(name="g4", bootstrap_with=clauses, with_proof=bool(slack)) as s:
                        if s.solve():
                            B = {v for v in s.get_model() if 1 <= v <= n}
                            verify(G, B, slack)
                            counts[slack] += 1
                            if slack or (k == 3 and shape == "caterpillar" and seed == 0):
                                print("WITNESS", k, shape, seed, "pentagons", cycles,
                                      "black", sorted(B), "imbalance", 2*len(B)-n, flush=True)
                            break
                        if slack:
                            counts[2] += 1
                            edges = sorted(tuple(sorted(e)) for e in G.edges())
                            out = Path(tempfile.mkdtemp(prefix="pentagon-unsat-"))
                            (out/"edges.json").write_text(json.dumps(edges))
                            CNF(from_clauses=clauses).to_file(str(out/"window.cnf"))
                            (out/"window.drup").write_text("\n".join(s.get_proof()) + "\n")
                            print("FULL-WINDOW UNSAT CANDIDATE", k, shape, seed, edges, str(out), flush=True)
                            checker = shutil.which("drat-trim")
                            if checker:
                                p = subprocess.run([checker, str(out/"window.cnf"), str(out/"window.drup")],
                                                   capture_output=True, text=True)
                                print("proof verified:", "s VERIFIED" in p.stdout, flush=True)
            assert sum(counts) == 128
            total = [a+b for a, b in zip(total, counts)]
            print("k,shape,n,last_seed,exact,quasi_only,no_quasi:",
                  k, shape, len(tree), sample[-1][0], *counts, flush=True)
    print("TOTAL exact,quasi_only,no_quasi:", *total)

test()
```
