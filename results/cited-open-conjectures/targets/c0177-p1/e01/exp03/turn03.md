```python
from itertools import combinations
import networkx as nx
from pysat.solvers import Minisat22

S = (1, 1, 2, 3)

def lobe(n, rt):
    g = nx.Graph()
    for i in range(n):
        g.add_edges_from(((i, (i+1)%n), (n+i, n+(i+2)%n), (i, n+i)))
    r = 1 if rt == "u1" else n
    a, b = set(g[0]) - {r}
    g.remove_node(0)
    g.add_edge(a, b)
    return g, r

# Seek two short templates P B^k Q, one per residue of n mod 4,
# valid for BOTH root choices. A root of colour 0 or 1, with no 3
# on a neighbour, suffices: after swapping 0 and 1 if necessary
# this realizes (0,1,1,2), or its complementary threshold (1,0,1,1).
def template(m, a, root_types):
    def col(i, h):
        if i < a:
            return i
        if i < a + 4*h:
            return m + (i-a)%4
        return i-4*h

    def x(i, layer, j):
        return 1 + 8*i + 4*layer + j

    clauses = set()
    for i in range(m+4):
        for layer in (0, 1):
            if (i, layer) == (0, 0):
                continue
            row = tuple(x(i,layer,j) for j in range(4))
            clauses.add(row)
            clauses.update((-u,-v) for u,v in combinations(row, 2))
    for h in range(5):
        n = m + 4*h
        def lit(v,j):
            return x(col(v%n,h), v//n, j)
        for rt in root_types:
            g, r = lobe(n,rt)
            clauses.update([(-lit(r,2),), (-lit(r,3),)])
            clauses.update((-lit(v,3),) for v in g[r])
            for v in g:
                for w, d in nx.single_source_shortest_path_length(g,v,3).items():
                    if v < w:
                        for j, s in enumerate(S):
                            if d <= s:
                                clauses.add(tuple(sorted({-lit(v,j), -lit(w,j)})))
    with Minisat22(bootstrap_with=sorted(clauses)) as sol:
        if not sol.solve():
            return None
        M = set(sol.get_model())
        def word(layer, ids):
            return ''.join('-' if (i,layer)==(0,0) else
                           str(next(j for j in range(4) if x(i,layer,j) in M)) for i in ids)
        return [(word(l,range(a)),word(l,range(m,m+4)),word(l,range(a,m)))
                for l in (0,1)]

def verify(m, rows, rt, h):
    n = m + 4*h
    u, v = [p + b*h + q for p,b,q in rows]
    assert len(u) == len(v) == n and u[0] == '-'
    g,r = lobe(n,rt)
    c = {z:int((u,v)[z//n][z%n]) for z in g}
    assert c[r] <= 1 and all(c[z] != 3 for z in g[r])
    for z in g:
        for w,d in nx.single_source_shortest_path_length(g,z,3).items():
            if w != z and c[z] == c[w]:
                assert d > S[c[z]]

for residue in (1,3):
    for m in range(5 if residue==1 else 7, 24, 4):
        found = False
        for a in range(2,m):
            ans = template(m,a,("u1","v0"))
            if ans is not None:
                for h in (*range(8),17):
                    for rt in ("u1","v0"):
                        verify(m,ans,rt,h)
                print("m =",m,"cut =",a,"works for both roots")
                print("outer (prefix, repeat, suffix):",ans[0])
                print("inner (prefix, repeat, suffix):",ans[1])
                found = True
                break
        if found:
            break
```
