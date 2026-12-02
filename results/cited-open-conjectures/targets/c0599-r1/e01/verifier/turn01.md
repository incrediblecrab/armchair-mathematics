```python
from itertools import combinations
from collections import Counter
from math import comb

def triple_counts(adj):
    counts = [0] * 4
    for u, v, w in combinations(adj, 3):
        k = (v in adj[u]) + (w in adj[u]) + (w in adj[v])
        counts[k] += 1
    return counts

H = {(i, j): set() for i in range(3) for j in range(28)}
def join(u, v):
    assert u != v and v not in H[u]
    H[u].add(v)
    H[v].add(u)

for i in range(3):
    for j, k in combinations(range(28), 2):
        join((i, j), (i, k))
    for j in range(14):
        join((i, 14+j), ((i+1) % 3, j))

degrees = Counter(map(len, H.values()))
assert len(degrees) == 1
d = next(iter(degrees))
h = triple_counts(H)
print("H: degrees, edges, triples by edge count:", degrees, sum(map(len, H.values()))//2, h)

n = len(H) - (d+1)
r = n-1-d
edges = n*r//2
# For an edge uv in X=complement(F), the count of third vertices
# adjacent to neither endpoint is n-2-2*(r-1) + |N(u) intersect N(v)|.
constant = edges * (n-2-2*(r-1))
limit = (h[2]-constant)//3
print("padding: n, complement degree, constant, triangle limit to tie or beat H:",
      n, r, constant, limit)

# Independent definition-level check on one explicit member of the base class.
F = {i: {(i+s) % n for s in range(-d//2, d//2+1) if s} for i in range(n)}
X = {i: set(F) - F[i] - {i} for i in F}
K = set(range(n, n+d+1))
P = F | {i: K-{i} for i in K}
assert all(len(a) == d for a in P.values())
sample_paths = triple_counts(P)[2]
sample_triangles = triple_counts(X)[3]
assert sample_paths == constant + 3*sample_triangles
print("circulant padding check: paths, complement triangles:", sample_paths, sample_triangles)

# A triangle S accounts for itself and at least sum_{w outside S} (deg_S(w)-1)
# other triangles containing an edge of S. Disjoint S give disjoint counts.
N = n-3
per_triangle = 1 + 3*(r-2) - N
print("two vertex-disjoint triangles force at least:", 2*per_triangle)

# Otherwise delete a triangle (any three vertices if triangle-free).
# The triangle-free remainder has minimum degree delta. A shortest odd cycle
# would have length >=5 and each vertex has <=2 neighbors on it.
delta = r-3
print("odd-cycle degree contradiction, lower vs upper:", 5*delta, 2*N)
assert 5*delta > 2*N

# In the resulting bipartition both parts have size >=delta. Each vertex
# therefore misses at most 'miss' vertices of its opposite part.
miss = (N-delta) - delta
# For a deleted vertex let s be its smaller neighbor count into the two parts.
# It has >=r-2 neighbors left. Count triangles via the other, larger set.
bounds = {s: s*max(0, max(s, r-2-s)-miss) for s in range(r//2+1)}
allowed = [s for s, low in bounds.items() if low <= limit]
internal_upper = 3*max(allowed) + comb(3, 2)
# In any cut on odd n, twice the difference in internal edge counts equals
# r times the difference in part sizes.
internal_lower = r//2
print("miss, allowed smaller neighbor counts, internal upper vs lower:",
      miss, allowed, internal_upper, internal_lower)
assert 2*per_triangle > limit and internal_upper < internal_lower
print("certified padding lower bound vs H:", constant+3*(limit+1), h[2])
```
