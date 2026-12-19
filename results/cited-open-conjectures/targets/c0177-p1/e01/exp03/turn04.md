```python
from itertools import product, combinations
import networkx as nx
from pysat.solvers import Minisat22

S = (1, 1, 2, 3)
T = list(product(*(range(k+1) for k in S)))

def lobe(n, rt):
    g = nx.Graph()
    for i in range(n):
        g.add_edges_from(((i, (i+1)%n), (n+i, n+(i+2)%n), (i, n+i)))
    r = 1 if rt == "u1" else n
    a, b = set(g[0]) - {r}
    g.remove_node(0)
    g.add_edge(a, b)
    return g, r

for rt in ("u1", "v0"):
    g, r = lobe(5, rt)
    vs = sorted(g)
    d = dict(nx.all_pairs_shortest_path_length(g))
    counts = [0]*48
    witness = None
    for word in product(range(4), repeat=len(vs)):
        c = dict(zip(vs, word))
        if any(c[v] == c[w] and d[v][w] <= S[c[v]] for v,w in combinations(vs,2)):
            continue
        cap = tuple(min([S[j]]+[d[r][v] for v in vs if c[v] == j]) for j in range(4))
        for i,t in enumerate(T):
            if all(a <= b for a,b in zip(t,cap)):
                counts[i] += 1
                if t == (0,1,1,2) and witness is None:
                    witness = ("-"+''.join(map(str,word[:4])), ''.join(map(str,word[4:])))
    print("n=5", rt, "table", ''.join(str(int(k>0)) for k in counts),
          "colourings", counts[0], "witness for (0,1,1,2)", witness)

# For n>=7 the largest possible table is 'at least one coordinate of t is zero'.
# Certify its four maximal profiles (two related by colour swap) using period-4
# templates. A violating path has <=4 vertices, so if h>=5 an unused 4-column
# block can be deleted while preserving the path, its colours, and the root.
def certificates(m, a, rt, pending):
    def x(i, layer, j):
        return 1 + 8*i + 4*layer + j
    clauses = set()
    for i, layer in product(range(m+4),range(2)):
        if (i,layer) != (0,0):
            row = tuple(x(i,layer,j) for j in range(4))
            clauses.add(row)
            clauses.update((-p,-q) for p,q in combinations(row,2))
    bounds = {j:set() for j in pending}
    for h in range(5):
        n = m + 4*h
        g,r = lobe(n,rt)
        def lit(v,j):
            layer,i = divmod(v,n)
            slot = i if i<a else (m+(i-a)%4 if i<a+4*h else i-4*h)
            return x(slot,layer,j)
        for v in g:
            for w,k in nx.single_source_shortest_path_length(g,v,3).items():
                if v<w:
                    for j in range(4):
                        if k <= S[j]:
                            clauses.add(tuple(sorted({-lit(v,j),-lit(w,j)})))
                if v == r:
                    for root_col in pending:
                        bounds[root_col].update(-lit(w,j) for j in range(4)
                                                if j != root_col and k < S[j])
    out = {}
    with Minisat22(bootstrap_with=sorted(clauses)) as sol:
        for j in sorted(pending):
            if sol.solve(assumptions=sorted(bounds[j])):
                model = set(sol.get_model())
                def word(layer, ids):
                    return ''.join('-' if (i,layer)==(0,0) else
                                   str(next(k for k in range(4) if x(i,layer,k) in model))
                                   for i in ids)
                rows = [tuple(word(l,ids) for ids in (range(a),range(m,m+4),range(a,m)))
                        for l in (0,1)]
                for h in range(5):
                    n = m+4*h
                    g,r = lobe(n,rt)
                    words = [p+b*h+q for p,b,q in rows]
                    c = {v:int(words[v//n][v%n]) for v in g}
                    assert c[r] == j
                    for v in g:
                        for w,k in nx.single_source_shortest_path_length(g,v,3).items():
                            assert v == w or c[v] != c[w] or k > S[c[v]]
                            assert v != r or c[w] == j or k >= S[c[w]]
                out[j] = rows
    return out

for first in (7,9):
    for rt in ("u1","v0"):
        pending = {0,2,3}
        for m in range(first,26,4):
            for a in range(2,m):
                found = certificates(m,a,rt,pending)
                for j,rows in found.items():
                    print("n =",m,"+ 4h;",rt,"maximal profile with zero at",j,
                          "outer/inner P[B]Q:",*(p+'['+b+']'+q for p,b,q in rows))
                pending -= found.keys()
                if not pending:
                    break
            if not pending:
                break
        assert not pending
```
