```python
from pathlib import Path
from itertools import combinations
from functools import cache
from multiprocessing import get_context
from queue import Empty
import networkx as nx

targets = [(24, 6, 10), (26, 7, 11)]  # n, forbidden blue matching size, target path order

def matching_number(R):
    @cache
    def m(i, j):
        if i >= j:
            return 0
        return max(m(i+1, j), m(i, j-1),
                   int(not R.has_edge(i, j)) + m(i+1, j-1))
    return m(0, len(R)-1)

def describe(source, R, ell):
    n = len(R)
    triangles = sum(nx.triangles(R).values()) // 3
    cliques = list(nx.find_cliques(nx.complement(R)))
    after = [max(len(c) - (d in c) for c in cliques) for d in range(n)]
    @cache
    def extend(i, j, left_next, remaining):
        if not remaining:
            return 1
        if j-i-1 < remaining:
            return 0
        if left_next:
            return sum(extend(v, j, False, remaining-1) for v in range(i+1, j)
                       if not R.has_edge(v, j))
        return sum(extend(i, v, True, remaining-1) for v in range(i+1, j)
                   if not R.has_edge(i, v))
    paths = sum(extend(i, j, True, ell-2) for i, j in combinations(range(n), 2)
                if not R.has_edge(i, j))
    print(dict(source=source, n=n, red_graph6=nx.to_graph6_bytes(R, header=False).strip().decode(),
               red_triangles=triangles, blue_nesting=matching_number(R),
               original_order_blue_AP=paths, blue_clique_after_each_deletion=after), flush=True)

def generate(n, forbidden, out):
    from pysat.solvers import Cadical195
    ids = iter(range(1, 100000))
    edge = {ij: next(ids) for ij in combinations(range(n), 2)}
    q = {}
    with Cadical195() as s:
        for i, j, k in combinations(range(n), 3):
            s.add_clause([-edge[i,j], -edge[i,k], -edge[j,k]])
        # q[h,i,j] is forced true whenever [i,j] contains h nested blue edges.
        for h in range(1, forbidden+1):
            for width in range(2*h, n+1):
                for i in range(n-width+1):
                    j = i+width-1
                    clause = [edge[i,j]]
                    if h > 1:
                        clause.append(-q[h-1,i+1,j-1])
                    if h < forbidden:
                        v = q[h,i,j] = next(ids)
                        clause.append(v)
                        if width > 2*h:
                            s.add_clause([-q[h,i+1,j], v])
                            s.add_clause([-q[h,i,j-1], v])
                    s.add_clause(clause)
        if not s.solve():
            out.put("UNSAT")
            return
        model = set(s.get_model())
        R = nx.empty_graph(n)
        R.add_edges_from(ij for ij, v in edge.items() if v in model)
        out.put(nx.to_graph6_bytes(R, header=False).strip())

# Only look for the cited supplement inside the task workspace; Table 27
# prints bounds, not its graph6 strings. Do not equate a new SAT model with
# the published model.
roots = [Path(p) for p in ("parsed_graphs", "ord-ram-num/parsed_graphs",
                           "ord-ram-num-main/parsed_graphs", "ord-ram-num-master/parsed_graphs")]
roots = [p for p in roots if p.is_dir() and not p.is_symlink()]
print("Local supplement directories:", list(map(str, roots)), flush=True)
found = set()
for root in roots:
    for f in root.rglob("*"):
        if not f.is_file() or f.is_symlink() or f.stat().st_size > 1_000_000:
            continue
        for line in f.read_bytes().splitlines():
            line = line.strip().removeprefix(b">>graph6<<")
            for n, h, ell in targets:
                if n in found or len(line) != 1+(n*(n-1)//2+5)//6 or line[0] != n+63:
                    continue
                if not all(63 <= b <= 126 for b in line):
                    continue
                G = nx.from_graph6_bytes(line)
                for R in (G, nx.complement(G)):
                    if not any(nx.triangles(R).values()) and matching_number(R) < h:
                        describe(str(f), R, ell)
                        found.add(n)
                        break

for n, h, ell in targets:
    if n in found:
        continue
    ctx = get_context("fork")
    out = ctx.Queue()
    p = ctx.Process(target=generate, args=(n, h, out))
    p.start()
    p.join(100)
    if p.is_alive():
        p.terminate()
        p.join()
        print(n, "independent seed search timed out; no conclusion", flush=True)
        continue
    try:
        g6 = out.get(timeout=1)
    except Empty:
        print(n, "seed generator exited without a result:", p.exitcode, flush=True)
        continue
    if g6 == "UNSAT":
        raise RuntimeError("Seed UNSAT contradicts Table 27; check encoding")
    R = nx.from_graph6_bytes(g6)
    assert not any(nx.triangles(R).values()) and matching_number(R) < h
    describe("independently regenerated Table-27-parameter witness, not published data", R, ell)
```
