```python
from collections import Counter
from math import isqrt
from random import Random
import networkx as nx

seed = 261103879
rng = Random(seed)

def edges(G):
    return sorted(tuple(sorted(e)) for e in G.edges())

def make_base(n, r):
    # The degree counts must satisfy -c1+c3+4*c6+7*c9 = 2*r-2.
    excess = 2*r - 2
    while True:
        c9 = rng.randrange((n+excess)//8 + 1)
        c6 = rng.randrange((n+excess-8*c9)//5 + 1)
        c3 = rng.randrange((n+excess-8*c9-5*c6)//2 + 1)
        c1 = c3 + 4*c6 + 7*c9 - excess
        c2 = n - c1 - c3 - c6 - c9
        if min(c1, c2) < 0:
            continue
        ds = [1]*c1 + [2]*c2 + [3]*c3 + [6]*c6 + [9]*c9
        if len(set(ds)) > 1 and nx.is_graphical(ds):
            break
    rng.shuffle(ds)
    G = nx.havel_hakimi_graph(ds)
    while not nx.is_connected(G):
        bridges = {tuple(sorted(e)) for e in nx.bridges(G)}
        a, b = rng.choice([e for e in edges(G) if e not in bridges])
        comp = nx.node_connected_component(G, a)
        c, d = rng.choice([e for e in edges(G) if e[0] not in comp])
        G.remove_edges_from([(a, b), (c, d)])
        G.add_edges_from([(a, c), (b, d)])
    nx.connected_double_edge_swap(G, nswap=6*n, seed=rng)
    assert nx.is_connected(G) and sorted(dict(G.degree()).values()) == sorted(ds)
    assert G.number_of_edges() == n-1+r
    return G

def threshold(products):
    # lo/S <= sum_p 2*products[p]/sqrt(p) <= hi/S.
    # S is divisible by all possible integral square roots of degree products.
    S = 18 * 2**20
    while True:
        lo = hi = 0
        for p, count in products.items():
            t = isqrt(4*S*S // p)
            lo += count*t
            hi += count*(t + (p*t*t != 4*S*S))
        if lo//S == hi//S:
            return lo//S + 1, (lo, hi, S)
        S *= 2

def insert(pivots, x):
    while x:
        j = x.bit_length()-1
        if j not in pivots:
            pivots[j] = x
            return True
        x ^= pivots[j]
    return False

seen = set()
rank_hist = Counter()
gap_hist = Counter()
q_values = []
vectors = simple = short = survivors = 0
closest = candidate = None

for i in range(256):
    n, r = 12+i%21, 2+i%8
    while True:
        G = make_base(n, r)
        E = edges(G)
        if tuple(E) not in seen:
            seen.add(tuple(E))
            break
    products = Counter(G.degree(a)*G.degree(b) for a, b in E)
    q, bounds = threshold(products)
    q_values.append(q)

    T = nx.bfs_tree(G, 0).to_undirected()
    chords = sorted(set(E)-set(edges(T)))
    assert len(chords) == r
    index = {e:j for j, e in enumerate(E)}
    basis = []
    for a, b in chords:
        path = nx.shortest_path(T, a, b)
        mask = 1 << index[a, b]
        for u, v in zip(path, path[1:]):
            mask |= 1 << index[tuple(sorted((u, v)))]
        basis.append(mask)

    masks = [0]*(1 << r)
    cycles = []
    for s in range(1, 1 << r):
        bit = s & -s
        mask = masks[s] = masks[s ^ bit] ^ basis[bit.bit_length()-1]
        H = nx.Graph()
        H.add_edges_from(e for j, e in enumerate(E) if (mask >> j) & 1)
        if all(d == 2 for _, d in H.degree()) and nx.is_connected(H):
            cycles.append((mask.bit_count(), s))
    vectors += (1 << r)-1
    simple += len(cycles)

    pivots = {}
    short_rank = 0
    for length, s in sorted(cycles):
        independent = insert(pivots, s)
        if length < q:
            short += 1
            short_rank += int(independent)
        if independent:
            critical = length  # Least length cutoff (inclusive) giving full rank.
    assert len(pivots) == r
    rank_hist[r, short_rank] += 1
    gap_hist[q-critical] += 1
    if closest is None or q-critical < closest[0]:
        closest = (q-critical, i, n, r, q, critical, dict(sorted(products.items())), bounds)

    survivors += (1 << (r-short_rank))-1
    if short_rank < r and candidate is None:
        w = next(w for w in range(1, 1 << r)
                 if all((w & s).bit_count()%2 == 0 for k, s in cycles if k < q))
        crossed = {e for j, e in enumerate(chords) if (w >> j) & 1}
        L = nx.Graph()
        for a, b in E:
            for t in (0, 1):
                L.add_edge((a, t), (b, t ^ int((a, b) in crossed)))
        assert nx.is_connected(L)
        radius = min(max(nx.single_source_shortest_path_length(L, v).values()) for v in L)
        lo, hi, S = bounds
        assert hi < q*S and q <= radius
        candidate = dict(base=E, crossed=sorted(crossed), radius=radius, q=q,
                         base_degree_product_counts=dict(products), lift_R_bounds=bounds)

print("seed, networkx, distinct bases:", seed, nx.__version__, len(seen))
print("nonzero vectors, simple cycles, simple cycles shorter than q:", vectors, simple, short)
print("(cycle rank, short-cycle rank): count", sorted(rank_hist.items()))
print("q range:", min(q_values), max(q_values))
print("q minus least full-rank cutoff: count", sorted(gap_hist.items()))
print("closest (gap,i,n,r,q,cutoff,product counts,(lo,hi,S)):", closest)
print("surviving nontrivial signings modulo switching:", survivors)
print("candidate:", candidate)
```
