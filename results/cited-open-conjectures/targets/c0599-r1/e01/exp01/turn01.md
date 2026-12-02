```python
from collections import Counter
from itertools import combinations

# Vertex 28*i+j is in clique i, with 0 <= j < 28.
N = [set() for _ in range(84)]
def add(u, v):
    assert u != v and v not in N[u]
    N[u].add(v)
    N[v].add(u)

for i in range(3):
    for a, b in combinations(range(28), 2):
        add(28*i + a, 28*i + b)
    for j in range(14):
        add(28*i + 14 + j, 28*((i+1) % 3) + j)

# Count unordered induced triples directly from the edge definition.
hist = Counter()
for u, v, w in combinations(range(84), 3):
    hist[(v in N[u]) + (w in N[u]) + (w in N[v])] += 1
assert all(len(row) == 28 for row in N)
print("H: vertices, edges, degree, P3s, triangles:",
      len(N), sum(map(len, N))//2, 28, hist[2], hist[3])

# In a triangle-free nonbipartite graph, a shortest odd cycle has
# length g >= 5 and each vertex has at most two neighbors on it.
# Thus g*delta <= 2*s is necessary.
for s, delta in [(55, 26), (52, 23)]:
    possible = [g for g in range(5, s+1, 2) if g*delta <= 2*s]
    print(f"possible shortest odd cycle lengths at ({s=}, {delta=}):", possible)
    assert not possible

# Fix a triangle T in the 26-regular complement B. Let a_k count
# outside vertices with k neighbors in T. Their 72 incidences with T
# determine a_1 once a_2 and a_3 are fixed.
touch = []
for a3 in range(53):
    for a2 in range(53-a3):
        a1 = 3*(26-2) - 2*a2 - 3*a3
        a0 = 52-a1-a2-a3
        if min(a0, a1) >= 0:
            touch.append(1 + a2 + 3*a3)
two_disjoint = 2*min(touch)
print("triangles containing an edge of T, lower bound:", min(touch))
print("two vertex-disjoint triangles, lower bound:", two_disjoint)

# Otherwise B-T is bipartite. Let a,b be its side sizes and put
# each vertex of T opposite a side containing at least 12 neighbors.
sides = [(a, 52-a) for a in range(53) if min(a, 52-a) >= 23]
internal = min(13*abs((a+t)-(b+3-t))
               for a, b in sides for t in range(4))
common = min(12+23-max(a, b) for a, b in sides)
# At most three internal edges are within T. Every triangle counted
# from a remaining internal edge has that edge as its unique internal edge.
no_disjoint = (internal-3)*common
print("no disjoint pair: internal edges, common neighbors per T-outside",
      "internal edge, triangle lower bound:", internal, common, no_disjoint)

# For uv in E(B), its number of common F-neighbors is
# 55-2*26 + |N_B(u) intersect N_B(v)|. Each B-triangle contributes 3.
mB = 55*26//2
tau_lower = min(two_disjoint, no_disjoint)
padded_lower = mB*(55-2*26) + 3*tau_lower
print("universal padded lower bound:", padded_lower)
print("certified strict gap over H:", padded_lower-hist[2])
assert (hist[2], two_disjoint, no_disjoint, padded_lower) == (2268, 42, 60, 2271)
```
