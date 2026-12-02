```python
from itertools import combinations
from functools import lru_cache
import networkx as nx
import sympy as sp

# Fix the neighborhood of vertex 0 by relabeling; do not require connectivity.
def cubic_graphs(i=1, need=(0, 2, 2, 2, 3, 3, 3, 3),
                 edges=((0, 1), (0, 2), (0, 3))):
    if i == 8:
        g = nx.Graph()
        g.add_nodes_from(range(8))
        g.add_edges_from(edges)
        yield g
        return
    available = [j for j in range(i + 1, 8) if need[j]]
    for nbrs in combinations(available, need[i]):
        d = list(need)
        d[i] = 0
        for j in nbrs:
            d[j] -= 1
        if all(d[j] <= 7 - i - 1 for j in range(i + 1, 8)):
            yield from cubic_graphs(i + 1, tuple(d),
                                    edges + tuple((i, j) for j in nbrs))

cube = nx.convert_node_labels_to_integers(nx.cubical_graph())
reps = [nx.disjoint_union(nx.complete_graph(4), nx.complete_graph(4)), cube]
freq = [0, 0]
for g in cubic_graphs():
    for i, rep in enumerate(reps):
        if nx.is_isomorphic(g, rep):
            freq[i] += 1
            break
    else:
        reps.append(g)
        freq.append(1)
assert len(reps) == 6 and all(freq)
print("Labeled cubic graphs with N(0)={1,2,3}, by class:", freq, flush=True)

def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b

def lattice(edges):
    full = (1 << len(edges)) - 1
    # Build connected-component partitions by adding one edge. Vertices not
    # incident to any retained edge remain singleton blocks.
    part = [None] * (full + 1)
    part[0] = tuple(range(8))
    trans = {}
    rank = bytearray(full + 1)
    for kept in range(full + 1):
        if kept:
            b = kept & -kept
            p = part[kept ^ b]
            key = p, b
            if key not in trans:
                u, v = edges[b.bit_length() - 1]
                a, c = sorted((p[u], p[v]))
                trans[key] = p if a == c else tuple(a if z == c else z for z in p)
            part[kept] = trans[key]
        f = full ^ kept
        rank[f] = f.bit_count() + 1 - len(set(part[kept]))
    assert rank[0] == 0 and rank[full] == 9
    cl = []
    flats = []
    for f in range(full + 1):
        h = f
        for b in bits(full ^ f):
            if rank[f | b] == rank[f]:
                h |= b
        cl.append(h)
        if h == f:
            flats.append(f)
    covers = {}
    for f in flats:
        row = []
        for b in bits(full ^ f):
            h = cl[f | b]
            diff = h ^ f
            if b == (diff & -diff):
                assert rank[h] == rank[f] + 1
                row.append((b, h))
        covers[f] = row
    return full, rank, flats, covers

def gamma(full, covers):
    # A cover is uniquely determined by its lower flat and label. Thus even
    # before filtering, there are <= 16**9 chains: no base-2**40 digit carries.
    @lru_cache(None)
    def count(f, last, prev_ascent):
        if f == full:
            return 1
        total = 0
        for label, h in covers[f]:
            asc = label > last
            if asc and (prev_ascent or h == full):
                continue
            total += count(h, label, asc) << (40 * asc)
        return total
    packed = count(0, full + 1, False)
    count.cache_clear()
    assert packed >> 200 == 0
    return [(packed >> (40*j)) % (1 << 40) for j in range(5)]

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))

x = sp.symbols("x")
for i, cubic in enumerate(reps):
    g = nx.complement(cubic)
    edges = sorted(tuple(sorted(e)) for e in g.edges())
    assert nx.is_connected(g) and len(edges) == 16
    full, rank, flats, covers = lattice(edges)
    coeff = gamma(full, covers)
    # Independent constant coefficient: subset expansion of chi at 0.
    mu = sum((-1)**f.bit_count() for f, r in enumerate(rank) if r == 9)
    assert coeff[0] == -mu > 0
    bonds4 = sum(1 for f, r in enumerate(rank)
                 if f.bit_count() == 4 and r == 3
                 and all(rank[f ^ b] == 3 for b in bits(f)))
    G = sp.Poly.from_list(coeff[::-1], gens=x, domain=sp.QQ)
    Q = G.exquo(G.gcd(G.diff())).monic()
    sturm = Q.sturm()
    vm = variations([sp.sign(p.LC()) * (-1)**p.degree() for p in sturm])
    vz = variations([sp.sign(p.eval(0)) for p in sturm])
    H = sp.Poly(sum(c*x**j*(1+x)**(8-2*j) for j, c in enumerate(coeff)), x)
    code = nx.to_graph6_bytes(cubic, header=False).decode().strip()
    print({"cubic_complement_graph6": code,
           "G_graph": ["K4,4", "two K4s plus matching"][i] if i < 2 else i+1,
           "four_edge_bonds": bonds4, "flat_count": len(flats),
           "gamma_low_to_high": coeff,
           "H_low_to_high": H.all_coeffs()[::-1],
           "squarefree_degree": Q.degree(), "V(-inf)": vm, "V(0)": vz,
           "deficit": Q.degree() - (vm-vz)}, flush=True)
```
