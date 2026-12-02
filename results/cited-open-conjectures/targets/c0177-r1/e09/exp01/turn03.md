```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

E = [(0,1),(1,2),(2,3),(3,4),(4,0),(5,7),(7,9),(6,9),(6,8),(8,5)]
E += [(v,v+5) for v in range(5)]
R = (1,1,2,3)
F = nx.Graph([e for e in E if e != (0,1)])
U = nx.Graph()
for off in (0,10):
    U.add_edges_from((off+x,off+y) for x,y in F.edges() if {x,y} != {6,9})
U.add_edges_from([(6,19),(16,9),(1,10)])

# Use the original lift definition directly: vertex (v,i) has label 10*i+v.
def lift(k):
    G = nx.Graph()
    for i in range(k):
        for v,w in E:
            j = i
            if (v,w) == (0,1):
                j = (i-1)%k
            elif (v,w) == (6,9) and i < 2:
                j = 1-i
            G.add_edge(10*i+v,10*j+w)
    return G

def edge_set(G):
    return {tuple(sorted(e)) for e in G.edges()}

old = nx.disjoint_union_all([nx.convert_node_labels_to_integers(H,ordering="sorted")
                             for H in (U,F)])
old.add_edges_from([(11,20),(21,0)])
print("Edges differing under previous verification labelling:",
      len(edge_set(old) ^ edge_set(lift(3))))
assert edge_set(U) == edge_set(lift(3).subgraph(range(20)))
assert {(a+20,b+20) for a,b in edge_set(F)} == edge_set(lift(3).subgraph(range(20,30)))

# Independent enumeration by full distance CNFs; retain minimum cost and
# one actual word for every joint left/right profile.
def enumerate_fragment(G, left, right, cap=None):
    n = len(G)
    ds = dict(nx.all_pairs_shortest_path_length(G))
    assert ds[left][right] >= 3
    def var(v,c):
        return 4*v+c+1
    clauses = []
    for v in range(n):
        xs = [var(v,c) for c in range(4)]
        clauses.append(xs)
        clauses.extend([-x,-y] for x,y in combinations(xs,2))
    for x,y in combinations(range(n),2):
        clauses.extend([-var(x,c),-var(y,c)] for c,r in enumerate(R) if ds[x][y]<=r)
    if cap is not None:
        clauses.extend([-var(v,3) for v in S] for S in combinations(range(n),cap+1))
    out, counts = {}, Counter()
    with Solver(name="g3",bootstrap_with=clauses) as s:
        while s.solve():
            pos = {x for x in s.get_model() if x>0}
            cs = [next(c for c in range(4) if var(v,c) in pos) for v in range(n)]
            w = "".join("ABCD"[c] for c in cs)
            d = w.count("D")
            def prof(p):
                return tuple(min([r]+[ds[p][v] for v in range(n) if cs[v]==c])
                             for c,r in enumerate(R))
            key = prof(left),prof(right)
            if key not in out or (d,w) < out[key]:
                out[key] = (d,w)
            counts[d] += 1
            s.add_clause([-var(v,c) for v,c in enumerate(cs)])
    print("order, port distance, colouring counts, joint profiles:",
          n, ds[left][right], sorted(counts.items()), len(out))
    return out

f = enumerate_fragment(F,0,1)
u = enumerate_fragment(U,0,11,2)
assert all(d==1 for d,w in f.values())
def fmt(p):
    return "".join(map(str,p))
for name,rows in [("F",f),("D-free U",{ab:dw for ab,dw in u.items() if not dw[0]})]:
    print(name, [(fmt(a),fmt(b),w) for (a,b),(d,w) in sorted(rows.items())])

def joins(a,b):
    return all(x+y>=r for x,y,r in zip(a,b,R))

# Every F has exactly one D. State value is therefore the cost in U,
# unchanged when appending F. The prior family witness bounds it by 2.
steps = {}
for b in {b for a,b in list(u)+list(f)}:
    best = {}
    for (l,r),(_,w) in f.items():
        if joins(b,l) and (r not in best or w<best[r]):
            best[r] = w
    steps[b] = best

states = {ab:(d,(w,)) for ab,(d,w) in u.items()}
seen, first_repeat = {}, None
n = 0
while first_repeat is None or n <= 6:
    sig = tuple(sorted((a,b,d) for (a,b),(d,_) in states.items()))
    if sig in seen and first_repeat is None:
        first_repeat = (seen[sig],n)
    seen.setdefault(sig,n)
    d,words = min(val for (a,b),val in states.items() if joins(a,b))
    k = n+2
    G,w = lift(k),"".join(words)
    assert len(w)==10*k and w.count("D")==n+d
    assert nx.is_connected(G) and all(t==3 for _,t in G.degree())
    conflicts = [(x,y,w[x],dist) for x,ds in nx.all_pairs_shortest_path_length(G,cutoff=3)
                 for y,dist in ds.items()
                 if x<y and w[x]==w[y] and dist<=R["ABCD".index(w[x])]]
    assert not conflicts, (k,words,conflicts[:5])
    print("k, optimal |D|, verified U/F words:",k,n+d,words)
    nxt = {}
    for (a,b),(d,ws) in states.items():
        for r,v in steps[b].items():
            val = d,ws+(v,)
            if (a,r) not in nxt or val<nxt[a,r]:
                nxt[a,r] = val
    states = nxt
    n += 1
print("First repeated full cost state (n=k-2):",first_repeat)
```
