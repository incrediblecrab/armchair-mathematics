```python
from collections import defaultdict
from itertools import combinations, permutations
from math import comb, factorial
import networkx as nx
from pysat.solvers import Solver

# Check the complete local join, not just equality of pendant colors.
# Vertex 18+i is the opposite endpoint of join i. Its two other edges
# receive the prescribed forbidden pair. Restricting to these stars keeps
# every possible distance-two conflict between the interiors of the pieces.
pieces = [
    (b'QgAQpW_CC?`??H?G?A??Q?@W?Ao', [16,17,4,6],
     [(0,15),(0,16),(0,17),(1,6),(1,14),(1,17),(2,5),(2,13),(2,17),
      (3,4),(3,11),(3,16),(4,12),(4,15),(5,6),(5,16),(6,15),(7,10),
      (7,13),(7,14),(8,9),(8,12),(8,14),(9,11),(9,13),(10,11),(10,12)]),
    (b'QgAQpW_C??o@?H?G?A??QA?W?Ao', [16,17,5,6],
     [(0,15),(0,16),(0,17),(1,6),(1,14),(1,17),(2,6),(2,13),(2,16),
      (3,5),(3,12),(3,17),(4,5),(4,11),(4,16),(5,15),(6,15),(7,10),
      (7,13),(7,14),(8,9),(8,12),(8,14),(9,11),(9,13),(10,11),(10,12)])
]

def signatures(j,h):
    # A cell consists of colors still interchangeable after all preceding
    # rows (pendant color, unordered forbidden pair) have been fixed.
    def visit(cells, rows, weight):
        if len(rows)==4:
            yield rows,weight
            return
        for p,cell in enumerate(cells):
            c = cell[0]
            rem = [v[1:] if i==p else v for i,v in enumerate(cells)]
            eligible = [i for i,v in enumerate(rem) if v and v[0]>=j]
            for a in eligible:
                for b in eligible:
                    if b<a or (a==b and len(rem[a])<2):
                        continue
                    d = (rem[a][0], rem[b][int(a==b)])
                    ways = comb(len(rem[a]),2) if a==b else len(rem[a])*len(rem[b])
                    nxt = [(c,)]
                    for i,v in enumerate(rem):
                        n = int(i==a)+int(i==b)
                        nxt.extend(s for s in (v[:n], v[n:]) if s)
                    yield from visit(nxt, rows+((c,tuple(sorted(d))),), weight*len(cell)*ways)
    yield from visit([tuple(range(j)),tuple(range(j,j+h))], (), 1)

def burnside(j,h):
    total = 0
    for p in permutations(range(j)):
        a = sum(i==x for i,x in enumerate(p))
        for q in permutations(range(h)):
            b = sum(i==x for i,x in enumerate(q))
            pairs = sum(i<x and q[x]==i for i,x in enumerate(q))
            n = a*(comb(b,2)+pairs) + b*(comb(max(b-1,0),2)+pairs)
            total += n**4
    den = factorial(j)*factorial(h)
    assert total%den==0
    return total//den

def norm(e):
    return tuple(sorted(e))

def test(g6,ports,edges,j,h):
    G = nx.Graph(edges)
    assert nx.is_isomorphic(G,nx.from_graph6_bytes(g6))
    assert len(G)==18 and set(dict(G.degree()).values())=={3}
    assert sorted(set(G[0])-{15})+sorted(set(G[15])-{0})==ports
    G.remove_nodes_from([0,15])
    J = [(p,18+i) for i,p in enumerate(ports)]
    G.add_edges_from(J)
    base = sorted(map(norm,G.edges()))
    stars = [[(18+i,22+2*i+b) for b in range(2)] for i in range(4)]
    for es in stars:
        G.add_edges_from(es)
    E = base+[e for es in stars for e in es]
    assert len(G)==28 and len(E)==34 and len(base)==26
    idx = {e:i for i,e in enumerate(E)}
    k = j+h
    def var(e,c):
        return 1+k*idx[e]+c
    C = []
    for e in E:
        row = [var(e,c) for c in range(k)]
        C.append(row)
        C.extend([-x,-y] for x,y in combinations(row,2))
    for e,f in combinations(E,2):
        meet = bool(set(e)&set(f))
        if meet or any(G.has_edge(x,y) for x in e for y in f):
            C.extend([-var(e,c),-var(f,c)] for c in range(0 if meet else j,k))
    L = nx.line_graph(G)
    distances = {norm(e):{norm(f):v for f,v in ds.items()}
                 for e,ds in nx.all_pairs_shortest_path_length(L)}
    I = [[e for e in base if p in e and e!=J[i]] for i,p in enumerate(ports)]
    assert all(len(es)==2 for es in I)
    cache = defaultdict(list)
    orbits = labeled = witnesses = 0
    sample = None
    with Solver(name="m22",bootstrap_with=C) as s:
        for rows,mult in signatures(j,h):
            orbits += 1
            labeled += mult
            t = tuple(c for c,d in rows)
            forbidden = sum(1<<(i*h+c-j) for i,(_,d) in enumerate(rows) for c in d)
            if any(not (own & forbidden) for own in cache[t]):
                continue
            fixed = list(zip(J,t))
            for es,(_,d) in zip(stars,rows):
                fixed.extend(zip(es,d))
            assert s.solve(assumptions=[var(e,c) for e,c in fixed]), (g6,j,h,rows)
            model = set(s.get_model())
            coloring = {e:next(c for c in range(k) if var(e,c) in model) for e in E}
            assert all(coloring[e]==c for e,c in fixed)
            assert all(distances[e][f]>=2+int(coloring[e]>=j)
                       for e,f in combinations(E,2) if coloring[e]==coloring[f])
            own = 0
            for i,es in enumerate(I):
                for e in es:
                    c = coloring[e]
                    if c>=j:
                        own |= 1<<(i*h+c-j)
            assert not (own & forbidden)
            cache[t].append(own)
            witnesses += 1
            if sample is None and len(set(t))==4 and len({d for c,d in rows})==4:
                sample = (rows,''.join(str(coloring[e]) for e in base))
    assert orbits==burnside(j,h)
    assert labeled==(j*comb(h,2)+h*comb(h-1,2))**4
    print("ports",ports,"palette",(j,h),"full signature orbits",orbits,
          "labeled signatures",labeled,"uncovered",0,"verified witnesses",witnesses,
          "sample (four rows, lex pendant-piece colors)",sample,flush=True)

for g6,ports,edges in reversed(pieces):
    for j,h in ((2,4),(1,7)):
        test(g6,ports,edges,j,h)
```
