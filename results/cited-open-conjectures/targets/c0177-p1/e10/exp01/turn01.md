```python
from collections import Counter
from itertools import combinations, permutations
from shutil import which
import networkx as nx

R = (1, 1, 2, 3)
P = tuple(permutations(range(5)))

def distance_table(g):
    return [dict(nx.single_source_shortest_path_length(g, v)) for v in range(len(g))]

def colourings(g, dist):
    n = len(g)
    conflicts = [[tuple(w for w in range(n) if w != v and dist[v][w] <= r)
                  for r in R] for v in range(n)]
    x = [-1] * n
    def visit(dom):
        if not dom:
            yield tuple(x)
            return
        v = min(dom, key=lambda u: (dom[u].bit_count(), -g.degree[u], u))
        mask = dom[v]
        while mask:
            bit = mask & -mask
            mask -= bit
            k = bit.bit_length() - 1
            rest = dom.copy()
            del rest[v]
            for w in conflicts[v][k]:
                if w in rest:
                    rest[w] &= ~bit
                    if not rest[w]:
                        break
            else:
                x[v] = k
                yield from visit(rest)
                x[v] = -1
    yield from visit(dict.fromkeys(range(n), 15))

def piece(g):
    g = nx.convert_node_labels_to_integers(g, ordering="sorted")
    ports = tuple(v for v in range(len(g)) if g.degree[v] == 2)
    assert len(ports) == 5
    ds = distance_table(g)
    witnesses = {}
    for x in colourings(g, ds):
        high = [[u for u, k in enumerate(x) if k == h] for h in (2, 3)]
        state = tuple((x[v], *(min([r] + [ds[v][u] for u in us])
                                for r, us in zip((2, 3), high))) for v in ports)
        witnesses.setdefault(state, x)
    states = tuple(witnesses)
    adj = {(i, j) for i in range(5) for j in range(5)
           if g.has_edge(ports[i], ports[j])}
    return g, ports, states, witnesses, adj

def compatible(a, b):
    return a[0] != b[0] and a[1]+b[1] >= 2 and a[2]+b[2] >= 3

def right_index(right, alphabet):
    states = right[2]
    allbits = (1 << len(states)) - 1
    ok = [{a: sum(1 << t for t, b in enumerate(states) if compatible(a, b[j]))
           for a in alphabet} for j in range(5)]
    both_d = {(i,j): sum(1 << t for t, b in enumerate(states)
                          if b[i][0] == b[j][0] == 3)
              for i,j in permutations(range(5), 2)}
    return allbits, ok, both_d

def join(left, right, p, index, count=False):
    allbits, ok, both_d = index
    for i, j in left[4]:
        if i < j:
            allbits &= ~both_d[p[i],p[j]]
    forbidden = [(i,j) for i,j in combinations(range(5), 2)
                 if (p[i],p[j]) in right[4]]
    total, witness = 0, None
    for a in left[2]:
        if any(a[i][0] == a[j][0] == 3 for i,j in forbidden):
            continue
        bits = allbits
        for i,j in enumerate(p):
            bits &= ok[j][a[i]]
            if not bits:
                break
        if bits:
            if witness is None:
                b = right[2][(bits & -bits).bit_length()-1]
                witness = left[3][a] + right[3][b]
            if not count:
                return witness
            total += bits.bit_count()
    return (total, witness) if count else witness

def expand(left, right, p):
    n = len(left[0])
    g = nx.disjoint_union(left[0], right[0])
    g.add_edges_from((left[1][i], n+right[1][j]) for i,j in enumerate(p))
    assert nx.is_connected(g) and all(d == 3 for _,d in g.degree())
    assert nx.number_of_selfloops(g) == 0 and not g.is_multigraph()
    return g

def check(g, x):
    ds = distance_table(g)
    assert len(x) == len(g) and all(k in range(4) for k in x)
    assert all(x[i] != x[j] or ds[i][j] > R[x[i]]
               for i,j in combinations(range(len(g)), 2))

# Exactly all five-port remainders on <=7 vertices: capping any such
# graph with a fresh pentagon realizes it as an induced-pentagon deletion.
lib = [("C5", piece(nx.cycle_graph(5)))]
for i,g in enumerate(nx.graph_atlas_g()):
    if len(g) == 7 and sorted(dict(g.degree()).values()) == [2]*5+[3]*2 and nx.is_connected(g):
        lib.append((f"atlas:{i}", piece(g)))
alphabet = {s for _,h in lib for a in h[2] for s in a}
indices = [right_index(h, alphabet) for _,h in lib]
cap = lib[0][1]
hist = Counter()
for p in P:
    g = expand(cap, cap, p)
    local, x = join(cap, cap, p, indices[0], count=True)
    full = sum(1 for _ in colourings(g, distance_table(g)))
    assert full == local  # all cap vertices are ports, so profiles count colourings
    is_pet = all((p[i],p[j]) not in cap[4] for i,j in cap[4])
    assert (full == 0) == is_pet
    hist[full] += 1
    if p in (P[0], tuple(2*i % 5 for i in range(5))):
        print("control", p, "colourings", full, "witness",
              None if x is None else "".join("ABCD"[k] for k in x))
print("C5/C5 histogram {full colourings: labelled matchings}", dict(sorted(hist.items())))
print("library (piece, distinct simultaneous profiles)", [(s,len(h[2])) for s,h in lib])

stats = Counter()
for i,(s,left) in enumerate(lib):
    for j in range(max(i, 1), len(lib)):
        t,right = lib[j]
        for p in P:
            g = expand(left,right,p)
            x = join(left,right,p,indices[j])
            if x is None:
                assert next(colourings(g, distance_table(g)), None) is None
                print("NON-PETERSEN FAILURE:", s,t,p, sorted(g.edges()))
                raise SystemExit
            check(g,x)
            stats[len(g)] += 1
print("non-bare/bare or non-bare/non-bare, verified colourable by order:", dict(sorted(stats.items())))
print("available generators:", {s:which(s) for s in ("geng","nauty-geng","multig","nauty-multig")})
```
