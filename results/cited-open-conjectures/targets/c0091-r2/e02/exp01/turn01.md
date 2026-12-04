```python
from collections import Counter, defaultdict, deque
from itertools import combinations
from importlib.util import find_spec
from shutil import which
import networkx as nx
from pysat.solvers import Solver

def colouring(G, k):
    V = sorted(G)
    ix = {v: i for i, v in enumerate(V)}
    def x(v, h): return 1 + k*ix[v] + h
    clauses = []
    top = k*len(V)
    for i, v in enumerate(V):
        row = [x(v,h) for h in range(k)]
        clauses.append(row)
        clauses.extend([-a,-b] for a,b in combinations(row, 2))
        # Rename colours in order of first appearance.
        for h in range(1,k):
            clauses.append([-x(v,h)] + [x(u,h-1) for u in V[:i]])
    for u,v in G.edges():
        clauses.extend([-x(u,h),-x(v,h)] for h in range(k))
    for v in V:
        N = sorted(G[v])
        if len(N) != 3: continue
        clauses.extend([-x(u,h) for u in N] for h in range(k))
        equal_pairs = []
        for a,b in combinations(N, 2):
            top += 1
            equal_pairs.append(top)
            clauses.extend([-top,-x(a,h),x(b,h)] for h in range(k))
        clauses.append(equal_pairs)
    with Solver(name='g3', bootstrap_with=clauses) as s:
        if not s.solve(): return None
        M = set(s.get_model())
    c = {v: next(h for h in range(k) if x(v,h) in M) for v in V}
    assert all(c[u]!=c[v] for u,v in G.edges())
    assert all(len({c[u] for u in G[v]})==2 for v in V if G.degree(v)==3)
    return c

G = nx.Graph()
for i in range(7):
    G.add_edges_from([(i,(i+1)%7),(i,7+i),(7+i,7+(i+2)%7)])
root_edges = {tuple(sorted(e)) for e in G.edges()}
seen = defaultdict(list)
def fresh(H):
    key = (len(H), H.number_of_edges(), nx.weisfeiler_lehman_graph_hash(H))
    bucket = seen[key]
    if any(nx.is_isomorphic(H,J) for J in bucket): return False
    bucket.append(H)
    return True

q = deque([G])
fresh(G)
counts = Counter()
while q:
    H = q.popleft()
    d = 21-H.number_of_edges()
    deleted = sorted(root_edges - {tuple(sorted(e)) for e in H.edges()})
    c = colouring(H, 4)
    if c is not None:
        counts[d,'4-SAT'] += 1
        if d <= 2:
            print("4-SAT deleted", deleted, "colours", ''.join(str(c[v]) for v in range(14)))
        continue
    c = colouring(H, len(H))
    if c is not None:
        print("GAP deleted", deleted, "colours", [c[v] for v in H], flush=True)
        break
    counts[d,'unrestricted-UNSAT'] += 1
    print("unrestricted-UNSAT deleted", deleted)
    for a,b in H.edges():
        J = H.copy()
        J.remove_edge(a,b)
        if fresh(J): q.append(J)
print("GP lattice counts:", sorted(counts.items()))
print("census tools:", {b:which(b) for b in ('geng','nauty-geng','genreg','shortg','nauty-shortg')})
print("canonicalisation modules:", {m:bool(find_spec(m)) for m in ('pynauty','igraph','rustworkx','rdkit')})
```
