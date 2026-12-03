```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import networkx as nx

def normals(k):
    sums = [tuple(q.count(i) for i in (1, 2, 3))
            for q in combinations_with_replacement(range(4), k)]
    return {tuple(x - y for x, y in zip(v, w))
            for v in sums for w in sums if v > w}

def cross(v, w):
    a, b, c = v
    x, y, z = w
    return b*z-c*y, c*x-a*z, a*y-b*x

# In the ordered simplex 0 < a < b < c < 1, partition by all
# triple-sum equalities modulo 1. Simplex facet normals occur here too.
# A repeated difference puts the cell in a two-sum equality plane.
# Thus every vertex denominator is bounded by the determinant below,
# and the cell has dimension at most two. A positive barycenter of
# affinely independent spanning vertices, weighted by their respective
# denominators, realizes the cell with modulus at most 3 * det_bound.
A, H = normals(2), normals(3)
crosses = {cross(v, w) for v, w in combinations(H, 2)}
det_bound = max(abs(a*x+b*y+c*z) for a,b,c in A for x,y,z in crosses)
limit = 3 * det_bound
print("vertex denominator bound:", det_bound, "modulus cutoff:", limit, flush=True)

triples = list(combinations_with_replacement(range(4), 3))
seen = set()
graph_stats = Counter()
noncanonical = Counter()
tested = repeated = max_vertices = 0

def submasks(m):
    s = m
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & m

def points(m, n):
    return [i for i in range(n) if (m >> i) & 1]

for n in range(4, limit + 1):
    for tail in combinations(range(1, n), 3):
        D = (0,) + tail
        tested += 1
        diffs = [(x-y) % n for x in D for y in D if x != y]
        if len(set(diffs)) == 12:
            continue
        repeated += 1
        labels = {}
        pattern = bytes(labels.setdefault((D[i]+D[j]+D[k]) % n, len(labels))
                        for i,j,k in triples)
        if pattern in seen:
            continue
        seen.add(pattern)

        blocks = {}
        for t in range(n):
            m = sum(1 << ((d+t) % n) for d in D)
            blocks.setdefault(m, t)
        cover = {s: t for m,t in blocks.items() for s in submasks(m)}

        for delta, mult in Counter(diffs).items():
            if mult < 2:
                continue
            p = 1 | (1 << delta)
            anchored = [m for m in blocks if m & p == p]
            if len(anchored) < 2:
                continue
            V = sorted({s for m in anchored for s in submasks(m)})
            g = nx.Graph()
            g.add_nodes_from(V)
            g.add_edges_from((x,y) for x,y in combinations(V, 2)
                             if (x | y) in cover)
            max_vertices = max(max_vertices, len(V))
            omega = outside = 0
            for clique in nx.find_cliques(g):
                size = len(clique)
                omega = max(omega, size)
                if size >= 17:
                    witness = sorted(clique[:17])
                    full = (1 << n) - 1
                    B = full ^ sum(1 << d for d in D)
                    shifts = []
                    for i, x in enumerate(witness):
                        row = []
                        for y in witness[i:]:
                            t = cover[x | y]
                            Bt = sum(1 << ((b+t) % n) for b in points(B, n))
                            assert Bt & (full ^ x) & (full ^ y) == Bt
                            row.append(t)
                        shifts.append(row)
                    print("COUNTEREXAMPLE n,D,delta:", n, D, delta)
                    print("omitted sets:", [points(x,n) for x in witness])
                    print("covering shifts, upper triangle including diagonal:", shifts)
                    print("density:", f"17/2^{n}", "vs", f"16/2^{n}")
                    raise SystemExit
                union = 0
                for x in clique:
                    union |= x
                if union not in cover:
                    outside = max(outside, size)
            assert omega >= 16
            graph_stats[len(anchored), omega] += 1
            noncanonical[outside] += 1

print("normalized D tested:", tested, "with repeated difference:", repeated)
print("distinct labelled triple-sum patterns with repeated difference:", len(seen))
print("anchored graph counts by (number of distinct anchor blocks, exact omega):",
      sorted(graph_stats.items()))
print("maximum vertex count:", max_vertices)
print("largest clique not lying under any one translate, counts (0 = none):",
      sorted(noncanonical.items()))
```
