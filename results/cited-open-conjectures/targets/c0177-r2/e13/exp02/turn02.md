```python
from itertools import combinations, product
import networkx as nx

def skeleton(k):
    m = 18*k + 4
    h = nx.Graph()
    h.add_nodes_from(range(m))
    def t(a, i, row, j):
        return 3*(2*(a*k + i) + row) + j
    chosen = []
    for a in range(3):
        s = 18*k + a
        h.add_edge(s, m-1)
        for i in range(k):
            for row in range(2):
                tri = [t(a,i,row,j) for j in range(3)]
                h.add_edges_from(combinations(tri, 2))
                h.add_edge(tri[1], t(a,(i+1)%k,row,0))
                chosen.append(tri[1])
            u, v = (t(a,i,row,2) for row in range(2))
            if i:
                h.add_edge(u, v)
            else:
                h.add_edges_from([(u,s), (s,v)])
    chosen += [18*k, 18*k+1]
    assert nx.is_connected(h) and all(d == 3 for _,d in h.degree())
    assert sorted(map(len, nx.connected_components(h.subgraph(range(m-1))))) == [6*k+1]*3
    return h, chosen

def expansion(h):
    g = nx.Graph()
    nb = [sorted(h[v]) for v in range(len(h))]
    for v in h:
        z = 9*v
        for i in range(6):
            g.add_edge(z+i, z+(i+1)%6)
            g.add_edge(z+i, z+6+i%3)
        for j,w in enumerate(nb[v]):
            if v < w:
                g.add_edge(z+6+j, 9*w+6+nb[w].index(v))
    assert nx.is_connected(g) and all(d == 3 for _,d in g.degree())
    return g, nb

def witness(h, nb, I):
    active = sorted(set(h)-I)
    assert all(not (set(nb[v]) & I) for v in I)
    assert all(set(nb[v])-I for v in h)

    f = h.subgraph(active).copy()
    dummy = len(h)
    odd = sorted(v for v,d in f.degree() if d%2)
    f.add_edges_from((v,dummy) for v in odd)
    fixed = {v:{} for v in active}
    for comp in nx.connected_components(f):
        for v,w in nx.eulerian_circuit(f.subgraph(comp), source=min(comp)):
            if dummy not in (v,w):
                fixed[v][nb[v].index(w)] = 0
                fixed[w][nb[w].index(v)] = 1

    offers = nx.Graph()
    templates = {}
    for v in active:
        known = fixed[v]
        assert len(known) == len(set(nb[v])-I)
        assert abs(2*sum(known.values())-len(known)) <= 1
        for bits in product(range(2), repeat=3):
            if sum(bits) not in (1,2) or any(bits[j] != b for j,b in known.items()):
                continue
            maj = [j for j in range(3) if bits[j] == int(sum(bits) == 2)]
            if set(maj).intersection(known):
                break
        else:
            raise AssertionError(("no port completion", v, known))
        c = [1-bits[i%3] for i in range(6)] + list(bits)
        ea, eb = [(i,(i+1)%6) for i in range(6) if c[i] == c[(i+1)%6]]
        a = next(i for i in ea if i%3 in known)
        templates[v] = c, a, eb
        for j in maj:
            offers.add_edge(v, tuple(sorted((v,nb[v][j]))))
    match = nx.algorithms.bipartite.maximum_matching(offers, top_nodes=active)
    assert all(v in match for v in active)

    colour = []
    for v in range(len(h)):
        if v in I:
            colour.extend((0,1,0,1,0,1,2,2,2))
        else:
            c, a, eb = templates[v]
            b = next(i for i in eb if nb[v][i%3] in match[v])
            c[a], c[b] = 2, 3
            colour.extend(c)
    return colour

r = (1,1,2,3)
for k in (3,4,5,8,12):
    h, chosen = skeleton(k)
    m = len(h)
    g, nb = expansion(h)
    close = [(u,v,d) for u,ds in nx.all_pairs_shortest_path_length(g,cutoff=3)
             for v,d in ds.items() if u < v]
    rows = []
    for n in range(len(chosen)+1):
        I = set(chosen[:n])
        c = witness(h, nb, I)
        assert len(c) == len(g) and all(c[u] != c[v] or d > r[c[u]] for u,v,d in close)
        assert I == {v for v in h if 3 not in c[9*v:9*v+9]}
        A, B = c.count(2), c.count(3)
        assert B == m-n and A+B == 3*m-B
        rows.append((B,A+B))
    print("k, blocks, vertices, #distinct budgets, (B,hits) at min/max B:",
          k,m,len(g),len(rows),rows[-1],rows[0])
    if k == 3:
        words = [''.join(map(str,c[9*v:9*v+9])) for v in range(m)]
        table = sorted(set(words))
        print("k=3 min-B witness; local words:", ' '.join(table))
        print("word indices in skeleton order (zero-based):", *map(table.index, words))
```
