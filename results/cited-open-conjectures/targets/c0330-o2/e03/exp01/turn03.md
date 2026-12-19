```python
from itertools import combinations
from functools import lru_cache
import networkx as nx

# Close the other possible degree, delta(G)=s+1. For a least-s failure
# there is no universal vertex. The incomplete-D cases were excluded in
# the log, so D=N_G(v) is a clique of size s+1 and |X|=8.
# Each x in X misses at most one vertex of D; call that vertex its color.
# All s+1 colors occur. If t vertices are colored and A=G[X], then
# e(F)=8+28+t-e(A)>=37 implies e(A)<=t-1.
#
# Two differently colored vertices have only s-1 common neighbors in D.
# If nonadjacent, they need a common neighbor in X for the required
# common s-clique. All colored vertices are consequently in one component
# (use a third vertex of different color for a same-color pair).
# The edge budget forces this component to be a tree on precisely the t
# colored vertices; all uncolored vertices are isolated in A.
def colorings(t, h):
    def rec(word, used):
        if used + t - len(word) < h:
            return
        if len(word) == t:
            yield word
            return
        for c in range(min(h, used + 1)):
            yield from rec(word + (c,), max(used, c + 1))
    yield from rec((), 0)

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def ordered_path(adj, pool, length):
    @lru_cache(None)
    def extend(x, left, k):
        if k == 1:
            return (x,)
        for y in bits(adj[x] & left):
            tail = extend(y, left ^ (1 << y), k - 1)
            if tail is not None:
                return (x,) + tail
        return None
    for x in bits(pool):
        ans = extend(x, pool ^ (1 << x), length)
        if ans is not None:
            return ans
    return None

def exact_target(adj, s):
    n = len(adj)
    full = (1 << n) - 1
    def centers(chosen, pool):
        if len(chosen) == s:
            common = full
            for x in chosen:
                common &= adj[x]
            if common.bit_count() >= 6:
                path = ordered_path(adj, common, 6)
                if path is not None:
                    return chosen, path
            return None
        while pool.bit_count() >= s - len(chosen):
            b = pool & -pool
            pool ^= b
            x = b.bit_length() - 1
            ans = centers(chosen + (x,), pool & adj[x])
            if ans is not None:
                return ans
        return None
    return centers((), full)

def adjacency(n, edges):
    adj = [0] * n
    for x, y in edges:
        adj[x] |= 1 << y
        adj[y] |= 1 << x
    return adj

def check_completion(s, T, col):
    # X=0..7, v=8, D=9..s+9.
    n = s + 10
    D = range(9, n)
    edges = list(T.edges()) + list(combinations(D, 2)) + [(8, y) for y in D]
    edges += [(x, y) for x in range(8) for y in D
              if x >= len(col) or y != 9 + col[x]]
    adj = adjacency(n, edges)
    missing = [(x,y) for x,y in combinations(range(n), 2)
               if not (adj[x] >> y & 1)]
    assert len(missing) == 37
    if exact_target(adj, s) is not None:
        return False
    cert = {}
    for x,y in missing:
        adj[x] ^= 1 << y
        adj[y] ^= 1 << x
        w = exact_target(adj, s)
        adj[x] ^= 1 << y
        adj[y] ^= 1 << x
        if w is None:
            return False
        cert[x,y] = w
    print("COUNTEREXAMPLE", s, "G edges", sorted(edges), "witnesses", cert)
    return True

for s in range(5, 17):
    counts = [0] * 4
    for t in range(s + 1, 9):
        words = list(colorings(t, s + 1))
        for T in nx.nonisomorphic_trees(t):
            T = nx.convert_node_labels_to_integers(T)
            nonedges = [(x, y, tuple(set(T[x]) & set(T[y])))
                        for x, y in combinations(range(t), 2)
                        if not T.has_edge(x, y)]
            for col in words:
                counts[0] += 1
                needed = [(x, y, mid) for x,y,mid in nonedges if col[x] != col[y]]
                if any(not mid for x,y,mid in needed):
                    continue
                counts[1] += 1
                # A nonadjacent different-color pair now has exactly s
                # common neighbors: s-1 in D and its unique tree midpoint.
                # They form a clique iff the midpoint misses one of the
                # two already excluded D vertices.
                if any(col[mid[0]] not in (col[x], col[y]) for x,y,mid in needed):
                    continue
                counts[2] += 1
                counts[3] += int(check_completion(s, T, col))
    print("delta=s+1", s, "trees/colorings, distance-pass, clique-pass, saturated",
          counts, flush=True)

# Exact equality certificate on the ten-vertex remainder. Joining K_s
# adds no missing edges. Any target in the join can exchange its centers
# with the universal K_s vertices, leaving a P6 in the remainder.
E = [(0,i) for i in (1,2,3)] + [(i,2*i+j) for i in (1,2,3) for j in (2,3)]
a = adjacency(10, E)
pool = (1 << 10) - 1
assert ordered_path(a, pool, 6) is None
cert = {}
for x,y in combinations(range(10), 2):
    if a[x] >> y & 1:
        continue
    a[x] |= 1 << y
    a[y] |= 1 << x
    p = ordered_path(a, pool, 6)
    assert p is not None and abs(p.index(x) - p.index(y)) == 1
    cert[x,y] = p
    a[x] ^= 1 << y
    a[y] ^= 1 << x
assert len(E) == 9 and len(cert) == 36
print("Equality construction: tree edges", E, "P6-free, additions certified", len(cert))
```
