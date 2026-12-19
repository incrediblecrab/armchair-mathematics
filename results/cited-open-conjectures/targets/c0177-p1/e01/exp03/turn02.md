```python
from itertools import combinations
import networkx as nx
from pysat.solvers import Minisat22

S = (1, 1, 2, 3)
# Maximal thresholds that allow any colour at the root, up to swapping 0 and 1.
profiles = [(0, 1, 2, 3), (1, 1, 0, 3), (1, 1, 2, 0)]
W = [(1, 0), (2, 0), (0, 1), (3, 1)]  # (outer colour, inner colour)

def lobe(n, rt):
    g = nx.Graph()
    for i in range(n):
        g.add_edges_from([(i, (i+1) % n), (n+i, n+(i+2) % n), (i, n+i)])
    r = 1 if rt == 'u1' else n
    a, b = set(g[0]) - {r}
    g.remove_node(0)
    g.add_edge(a, b)
    return g, r

def cert(n, rt, t):
    g, r = lobe(n, rt)
    d = dict(nx.all_pairs_shortest_path_length(g, cutoff=3))
    def x(v, j):
        return 4*(v-1)+1+j
    cnf = []
    for v in g:
        row = [x(v,j) for j in range(4)]
        cnf.append(row)
        cnf.extend([-a,-b] for a,b in combinations(row, 2))
        cnf.extend([-x(v,j),-x(w,j)] for w,k in d[v].items() if w>v
                   for j in range(4) if k <= S[j])
        cnf.extend([-x(v,j)] for j in range(4) if d[r].get(v,4) < t[j])
    # Require four consecutive identical 4-column blocks, not touching columns
    # n-1, 0, 1. Inserting a fifth block lets us delete an unvisited copy for
    # any path of length <=3 (at most four vertices), mapping it to the base.
    with Minisat22(bootstrap_with=cnf) as solver:
        for start in sorted(range(2,n-16), key=lambda a: abs(2*a+15-n)):
            for phase in range(4):
                assume = [x(v,j) for h in range(16)
                          for v,j in zip((start+h, n+start+h), W[(phase+h)%4])]
                if solver.solve(assumptions=assume):
                    m = set(solver.get_model())
                    c = {v: next(j for j in range(4) if x(v,j) in m) for v in g}
                    return start, [('-' if i == 0 else str(c[i]),str(c[n+i]))
                                   for i in range(n)]
    return None

def verify(n, rt, t, cols):
    g, r = lobe(n, rt)
    c = {v: int(cols[v%n][int(v>=n)]) for v in g}
    for v in g:
        for w, k in nx.single_source_shortest_path_length(g,v,cutoff=3).items():
            if w != v and c[w] == c[v]:
                assert k > S[c[v]]
            if v == r:
                assert k >= t[c[w]]

for rem in (1,3):
    for n in range(21 if rem==1 else 23, 50, 4):
        rows = []
        for rt in ('u1','v0'):
            for t in profiles:
                ans = cert(n,rt,t)
                if ans is None:
                    break
                a, cols = ans
                block = cols[a:a+4]
                assert cols[a:a+16] == block*4
                for extra in (0,1,2,5):
                    verify(n+4*extra, rt, t, cols[:a]+block*extra+cols[a:])
                rows.append((rt,t,a,''.join(x for x,y in cols),''.join(y for x,y in cols)))
            else:
                continue
            break
        if len(rows) == 6:
            print("Base length", n, "covers all n+4k, k>=0.")
            print("root, threshold, repeat start (0-based), outer word, inner word")
            for row in rows:
                print(*row)
            break
    else:
        print("No common pumpable base found for residue", rem)
```
