```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
import networkx as nx

# Each side needs at least three distinct core attachments: the opposite
# center and its three leaves on this side are independent, and deleting
# at most two vertices from a tight core cannot lower its independence number.
# Tight cores have minimum degree two, so each attachment uses a distinct
# degree-two port. Hence only 16-vertex cores with >=6 ports matter.
#
# Two degree-two vertices cannot share a neighbor: triangle-freeness makes
# them nonadjacent, and deleting their combined closed neighborhoods removes
# at most five vertices, leaving alpha >= 5, which extends to size 7.
# Thus the ports form isolated vertices and adjacent pairs; each remaining
# vertex meets at most one port. In particular there are at most eight ports,
# and their number is even by the handshake lemma. Suppressing port paths
# gives a matching of paths with one or two internal vertices. Deleting
# these paths leaves a simple graph Q of degrees two and three.

def pairings(items):
    if not items:
        yield ()
        return
    x = items[0]
    for i in range(1, len(items)):
        for p in pairings(items[1:i] + items[i+1:]):
            yield ((x, items[i]),) + p

@lru_cache(None)
def cubic_shapes(h):
    if not h:
        return [()]
    raw = {tuple(sorted(tuple(sorted((a//3, b//3))) for a,b in p))
           for p in pairings(tuple(range(3*h)))}
    perms = list(permutations(range(h)))
    return sorted({min(tuple(sorted(tuple(sorted((f[a], f[b]))) for a,b in e))
                       for f in perms) for e in raw})

def cycles(rem, lo=4):
    yield ()
    for d in range(lo, rem+1):
        for rest in cycles(rem-d, d):
            yield (d,) + rest

def distribute(s, n):
    if n == 0:
        if s == 0:
            yield ()
        return
    if n == 1:
        yield (s,)
        return
    for v in range(s+1):
        for rest in distribute(s-v, n-1):
            yield (v,) + rest

def insert_new(buckets, G):
    key = nx.weisfeiler_lehman_graph_hash(G)
    bucket = buckets[key]
    if any(nx.is_isomorphic(G, H) for H in bucket):
        return False
    bucket.append(G)
    return True

def residuals(b, m):
    # Q has 2m degree-two vertices and h=b-2m degree-three vertices.
    # Its cycle components have length >=4. Suppressing degree-two vertices
    # elsewhere leaves a cubic multigraph (including loops and parallel edges).
    h = b - 2*m
    seen = defaultdict(list)
    for lens in cycles(2*m):
        for shape in cubic_shapes(h):
            for div in distribute(2*m-sum(lens), len(shape)):
                next_v = h
                edges = []
                for (u,v), s in zip(shape, div):
                    path = (u,) + tuple(range(next_v, next_v+s)) + (v,)
                    next_v += s
                    edges.extend(zip(path, path[1:]))
                for d in lens:
                    edges.extend((next_v+i, next_v+(i+1)%d) for i in range(d))
                    next_v += d
                assert next_v == b
                if any(u == v for u,v in edges):
                    continue
                Q = nx.Graph()
                Q.add_nodes_from(range(b))
                Q.add_edges_from(edges)
                if Q.number_of_edges() != len(edges) or any(nx.triangles(Q).values()):
                    continue
                if insert_new(seen, Q):
                    yield Q

def alpha(G):
    adj = [sum(1 << u for u in G[v]) for v in range(len(G))]
    @lru_cache(None)
    def opt(s):
        if not s:
            return 0
        bit = s & -s
        t = s ^ bit
        return max(opt(t), 1 + opt(t & ~adj[bit.bit_length()-1]))
    return opt((1 << len(G))-1)

def maximum_masks(G, k):
    sets = [0]
    for v in range(len(G)):
        adj = sum(1 << u for u in G[v])
        sets += [s | (1 << v) for s in sets if not s & adj]
    assert max(map(int.bit_count, sets)) == k
    return [s for s in sets if s.bit_count() == k]

for r in (6, 8):
    b = 16-r
    kept = defaultdict(list)
    qcounts = Counter()
    examined = 0
    for m in range((r+1)//2, min(r,b//2)+1):
        for Q in residuals(b, m):
            qcounts[m] += 1
            endpoints = tuple(v for v in Q if Q.degree(v) == 2)
            for P in pairings(endpoints):
                for double in combinations(range(m), r-m):
                    if any(i not in double and Q.has_edge(u,v)
                           for i,(u,v) in enumerate(P)):
                        continue
                    G = Q.copy()
                    G.add_nodes_from(range(b,16))
                    j = b
                    for i,(u,v) in enumerate(P):
                        path = (u,j,j+1,v) if i in double else (u,j,v)
                        G.add_edges_from(zip(path, path[1:]))
                        j += len(path)-2
                    assert j == 16
                    examined += 1
                    if alpha(G) == 6 and nx.check_planarity(G)[0]:
                        insert_new(kept, G)
    tight = [G for bucket in kept.values() for G in bucket]
    print("ports", r, "residual Q classes by path count", sorted(qcounts.items()),
          "matching/path assignments tested", examined, "tight planar classes", len(tight))
    survivors = []
    for G in tight:
        maxima = maximum_masks(G,6)
        port_bits = sum(1 << v for v in range(b,16))
        profiles = {s & port_bits for s in maxima}
        # Disjoint transversals exist iff the ports can be partitioned into
        # two transversals: assign any unused ports arbitrarily.
        splits = []
        for d in range(3,r-2):
            for A in combinations(range(b,16),d):
                if b not in A:
                    continue
                a = sum(1 << v for v in A)
                if all(s & a and s & (port_bits ^ a) for s in profiles):
                    splits.append(A)
        if splits:
            code = nx.to_graph6_bytes(G, header=False).decode().strip()
            survivors.append(code)
            print("extension core", repr(code), "ports", list(range(b,16)),
                  "maximum sets", len(maxima), "unordered transversal partitions", len(splits),
                  "edges", sorted(tuple(sorted(e)) for e in G.edges()))
    print("cores admitting two disjoint port transversals:", len(survivors), flush=True)
```
