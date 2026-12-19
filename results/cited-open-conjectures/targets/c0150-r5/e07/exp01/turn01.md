```python
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
import networkx as nx

P = 998244353
Q = (3, 9)
L = {q: [0] + [pow((1 - pow(q, j, P)) % P, -1, P) for j in range(1, 56)]
     for q in Q}

def tree_code(adj):
    deg = list(map(len, adj))
    layer = [v for v, d in enumerate(deg) if d == 1]
    left = len(adj)
    while left > 2:
        left -= len(layer)
        nxt = []
        for v in layer:
            for w in adj[v]:
                deg[w] -= 1
                if deg[w] == 1:
                    nxt.append(w)
        layer = nxt
    assert len(layer) == left

    def rooted(v, parent):
        return "(" + "".join(sorted(rooted(w, v) for w in adj[v] if w != parent)) + ")"

    if left == 1:
        return "1" + rooted(layer[0], -1)
    u, v = layer
    return "2" + "".join(sorted((rooted(u, v), rooted(v, u))))

def residue(adj, q, root):
    weights = L[q]
    def visit(v, parent):
        f = [0, 1]
        for w in adj[v]:
            if w == parent:
                continue
            g, s = visit(w, v)
            h = [s] + [-a for a in g[1:]]
            t = [0] * (len(f) + len(h) - 1)
            for i, a in enumerate(f[1:], 1):
                for j, b in enumerate(h):
                    t[i+j] += a*b
            f = [a % P for a in t]
        return f, sum(a*b for a, b in zip(f, weights)) % P
    f, s = visit(root, -1)
    assert len(f) == len(adj) + 1
    return s

def run(name, G, expected):
    E = sorted(tuple(sorted(e)) for e in G.edges())
    k, m = len(G), len(E)
    n = k + 3*m
    assert set(G) == set(range(k))
    arcs = [arc for u, v in E for arc in ((u, v), (v, u))]
    index = {arc: i for i, arc in enumerate(arcs)}
    group = list(nx.algorithms.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
    perms = [[index[g[u], g[v]] for u, v in arcs] for g in group]
    assert len({g[0] for g in perms}) == 2*m

    # Arc (u,v) denotes the interior cut nearer u on the u--v path.
    orbit = {}
    num_orbits = 0
    for a, b in combinations(range(2*m), 2):
        if a//2 == b//2 or (a, b) in orbit:
            continue
        for g in perms:
            pair = tuple(sorted((g[a], g[b])))
            assert orbit.setdefault(pair, num_orbits) == num_orbits
        num_orbits += 1
    assert len(orbit) == 4*comb(m, 2)

    base = [[] for _ in range(n)]
    removable = []
    for i, (u, v) in enumerate(E):
        a = k + 3*i
        path = (u, a, a+1, a+2, v)
        for x, y in zip(path, path[1:]):
            base[x].append(y)
            base[y].append(x)
        removable.extend(((a, a+1), (a+1, a+2)))

    def build(cuts):
        adj = [a.copy() for a in base]
        for i in cuts:
            x, y = removable[i]
            adj[x].remove(y)
            adj[y].remove(x)
        return adj

    representatives = {}
    inventories = defaultdict(set)
    records = spanning = 0
    for outside in combinations(range(m), m-k+1):
        parent = list(range(k))
        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x
        for i, (u, v) in enumerate(E):
            if i in outside:
                continue
            x, y = find(u), find(v)
            if x == y:
                break
            parent[x] = y
        else:
            spanning += 1
            for bits in product((0, 1), repeat=len(outside)):
                cuts = tuple(2*i+b for i, b in zip(outside, bits))
                code = tree_code(build(cuts))
                representatives.setdefault(code, cuts)
                inventory = tuple(sorted(orbit[pair] for pair in combinations(cuts, 2)))
                inventories[inventory].add(code)
                records += 1
    assert records == expected == spanning * 2**(m-k+1)

    values = {}
    for code, cuts in representatives.items():
        adj = build(cuts)
        values[code] = tuple(residue(adj, q, 0) for q in Q)
    first_code = next(iter(representatives))
    adj = build(representatives[first_code])
    assert values[first_code] == tuple(residue(adj, q, n-1) for q in Q)

    matching = {pair for codes in inventories.values()
                for pair in combinations(sorted(codes), 2)}
    def tied_pairs(xs):
        return sum(comb(c, 2) for c in Counter(xs).values())
    by_value = defaultdict(list)
    for code, val in values.items():
        by_value[val].append(code)

    print(name, dict(order=n, spanning=spanning, records=records,
          nonisomorphic=len(values), all_pairs=comb(len(values), 2),
          edge_pair_orbits=num_orbits, inventories=len(inventories),
          codes_in_multiple_inventories=sum(c > 1 for c in
              Counter(code for codes in inventories.values() for code in codes).values()),
          inventory_matching_pairs=len(matching),
          matching_tied_at_3=sum(values[a][0] == values[b][0] for a,b in matching),
          matching_tied_at_both=sum(values[a] == values[b] for a,b in matching),
          all_tied_at_3=tied_pairs(x for x,y in values.values()),
          all_tied_at_9=tied_pairs(y for x,y in values.values()),
          all_tied_at_both=tied_pairs(values.values())), flush=True)
    if matching:
        a, b = min(matching)
        print("Example with a shared two-cut inventory (oriented cuts, residues at 3 and 9):",
              [(tuple(arcs[i] for i in representatives[c]), values[c])
               for c in (a, b)], flush=True)
        # Representatives need not realize their common inventory; the counts above
        # use every presentation. Print E to make all representatives reconstructible.
    print("Host edges:", E, flush=True)
    for val, codes in by_value.items():
        if len(codes) > 1:
            print("MODULAR TIE, NOT YET CERTIFIED:", val,
                  [(c, tuple(arcs[i] for i in representatives[c])) for c in codes],
                  flush=True)

run("K3,3", nx.complete_bipartite_graph(3, 3), 1296)
run("Cube", nx.cubical_graph(), 12288)
run("Petersen", nx.petersen_graph(), 128000)
```
