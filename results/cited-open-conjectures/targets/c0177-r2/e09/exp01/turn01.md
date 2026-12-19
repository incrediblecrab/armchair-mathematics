```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

R = (1, 1, 2, 3)
H = nx.cycle_graph(16)
chords = [(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)]
H.add_edges_from(chords)
assert all(d == 3 for _, d in H.degree())

def expand(S):
    G = nx.Graph()
    blocks, end = {}, {}
    for i in range(16):
        t = len(G)
        w = list(range(t, t + (9 if i in S else 1)))
        blocks[i] = w
        G.add_nodes_from(w)
        if i in S:
            for j in range(6):
                G.add_edge(t+j, t+(j+1)%6)
                G.add_edge(t+j, t+6+j%3)
        for j, u in enumerate(sorted(H[i])):
            end[i,u] = t+6+j if i in S else t
    G.add_edges_from((end[i,u], end[u,i]) for i,u in H.edges())
    assert len(G) == 16+8*len(S) and nx.is_connected(G)
    assert nx.number_of_selfloops(G) == 0 and all(d == 3 for _,d in G.degree())
    return G, blocks

def var(i,c):
    return 4*i+c+1

def instance(G):
    D = dict(nx.all_pairs_shortest_path_length(G))
    clauses = []
    for i in G:
        row = [var(i,c) for c in range(4)]
        clauses.append(row)
        clauses.extend([-a,-b] for a,b in combinations(row,2))
    for i,j in combinations(G,2):
        for c,r in enumerate(R):
            if D[i][j] <= r:
                clauses.append([-var(i,c),-var(j,c)])
    return D, clauses

def solve(G, D, clauses, k=None):
    extra = [] if k is None else CardEnc.atmost(
        [var(i,3) for i in G], bound=k, top_id=4*len(G),
        encoding=EncType.seqcounter).clauses
    with Solver(name="g4", bootstrap_with=clauses+extra) as sat:
        if not sat.solve():
            return None
        pos = set(x for x in sat.get_model() if x > 0)
    cols = []
    for i in range(len(G)):
        c, = [c for c in range(4) if var(i,c) in pos]
        cols.append(c)
    minima = tuple(min((D[i][j] for i,j in combinations(G,2)
                        if cols[i] == cols[j] == c), default=float("inf"))
                   for c in range(4))
    assert all(m > r for m,r in zip(minima,R))
    assert k is None or cols.count(3) <= k
    return cols, minima

for S in ({0,1,2}, {0,1,2,4,5,6}):
    G, blocks = expand(S)
    D, cnf = instance(G)
    raw = solve(G,D,cnf)
    print("seed", sorted(S), "n,m,clauses", len(G), G.number_of_edges(), len(cnf),
          "unrestricted", "UNSAT" if raw is None else ("SAT",raw[0].count(3)), flush=True)
    if raw is None:
        continue
    e = list(H.subgraph(S).edges())
    vc = next(k for k in range(len(S)+1) if any(
        all(u in T or v in T for u,v in e) for T in combinations(S,k)))
    print("expanded-induced edges", sorted(e), "minimum vertex cover", vc)
    for k in range(raw[0].count(3)+1):
        res = solve(G,D,cnf,k)
        if res is None:
            print("  |B| <=", k, "UNSAT", flush=True)
            continue
        cols, mins = res
        print("  minimum |B|", cols.count(3), "class minimum distances", mins)
        print("  colouring in base-block order; hexagon 0..5 then ports by ascending former neighbour:")
        print(" ", " ".join("".join(str(cols[x]) for x in blocks[i]) for i in range(16)), flush=True)
        break

E = {tuple(sorted(e)) for e in H.edges()}
syms = [(a,b) for a in (1,-1) for b in range(16)
        if {tuple(sorted(((a*u+b)%16,(a*v+b)%16))) for u,v in E} == E]
def image(mask,a,b):
    return sum(1 << ((a*i+b)%16) for i in range(16) if mask >> i & 1)
counts = Counter(m.bit_count() for m in range(1<<16)
                 if all(m <= image(m,a,b) for a,b in syms))
print("rim dihedral stabilizer x->a*x+b:", syms)
print("expansion-subset orbits by size:", sorted(counts.items()), "total", sum(counts.values()))
```
