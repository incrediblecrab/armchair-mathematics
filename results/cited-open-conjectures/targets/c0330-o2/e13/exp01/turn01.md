```python
from collections import Counter
from itertools import combinations
from math import comb
import networkx as nx

def adjacency(G):
    return [sum(1 << v for v in G[u]) for u in range(len(G))]

def path7(A, count=False):
    def extend(u, used, left):
        if not left:
            return 1
        choices = A[u] & ~used
        total = 0
        while choices:
            bit = choices & -choices
            choices ^= bit
            total += extend(bit.bit_length() - 1, used | bit, left - 1)
            if total and not count:
                return 1
        return total
    if count:
        return sum(extend(u, 1 << u, 6) for u in range(len(A))) // 2
    return any(extend(u, 1 << u, 6) for u in range(len(A)))

def repairs(G, count=False):
    A = adjacency(G)
    for u, v in nx.non_edges(G):
        A[u] ^= 1 << v
        A[v] ^= 1 << u
        yield path7(A, count)
        A[u] ^= 1 << v
        A[v] ^= 1 << u

T = nx.Graph()
T.add_edge(0, 7)
for root in (0, 7):
    for i in range(1, 7):
        T.add_edge(root + (i - 1)//2, root + i)
hist = Counter(repairs(T, count=True))
print("baseline tree: edges, original P7 copies, repair histogram (#copies: #nonedges):",
      T.number_of_edges(), path7(adjacency(T), True), dict(sorted(hist.items())))
assert T.number_of_edges() == 13 and not path7(adjacency(T))
assert 0 not in hist and sum(hist.values()) == 78

# With <=12 edges on 14 vertices there are at least two tree components.
# Each is internally saturated, since a P7 using an internal added edge
# cannot leave that component. A repair between tree centers gives a path
# with at most rad(T1) + 1 + rad(T2) edges.
small = Counter()
for n in range(1, 14):
    trees = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    for H in trees:
        diam = nx.diameter(H)
        if diam <= 5 and all(repairs(H)):
            small[n, (diam + 1)//2] += 1
pairs = [(i, j) for i in small for j in small
         if i[0] + j[0] <= 14 and i[1] + j[1] >= 5]
print("internally saturated proper tree components (order,radius):", dict(small))
print("compatible pairs:", pairs)
assert not pairs
p = 13
threshold = comb(14, 2) - p + 1

# Test the omission argument under the proposed degree cap.
r, cap, Q = 7, 10, comb(7, 2) - 6 + 1
slack = [cap*(r-j) + j*j + 2*Q - threshold for j in range(8)]
allowed = {j for j, b in enumerate(slack) if b >= 0}
print("required complement edges, Q, slack at j=0..7:", threshold, Q, slack)

# For disjoint omissions, enumerate every allowed set of cross-block holes.
full_edges = Counter()
for h in range(slack[7] + 1):
    for holes in combinations(range(49), h):
        rows = {x//7 for x in holes}
        cols = {x%7 for x in holes}
        full_edges[(7-len(rows))*(7-len(cols))] += 1
assert min(full_edges) > 0
# Repair a full-row/full-column edge. With a,b omitted in the two
# blocks, its endpoints retain 6-b and 6-a cross neighbors.
splits = [(a,b) for a in range(7) for b in range(7)
          if a+b <= 7 and max(6-a, 6-b) <= 5
          and 7-a in allowed and 7-b in allowed]
print("distance 7: hole patterns, minimum full/full edges, feasible repair splits:",
      sum(full_edges.values()), min(full_edges), splits)
assert not splits
h = max(allowed - {7})

# Twice the charge for an anchor vertex is 2*out + inside.
profiles = [(inside, out) for inside in range(7) for out in range(cap+1)
            if inside+out <= cap and out <= 5+h+int(inside == 0)]
best = max(i+2*o for i,o in profiles)
tight = [(i,o) for i,o in profiles if i+2*o == best]
print("anchor: h, upper edge bound, equality profiles (inside,outside):",
      h, Q+r*best//2, tight)
assert 2*Q + r*best == 2*threshold

# Test the degree-five obstruction on EVERY subgraph of complement(P7).
edges = [(i,j) for i,j in combinations(range(7),2) if j-i != 1]
bad = 0
for mask in range(1 << len(edges)):
    A = [0]*7
    for bit,(i,j) in enumerate(edges):
        if mask >> bit & 1:
            A[i] |= 1 << j
            A[j] |= 1 << i
    high = [i for i in range(7) if A[i].bit_count() >= 5]
    bad += any(not (A[i] >> j & 1) for i,j in combinations(high,2))
print("path-complement subgraphs tested, with nonadjacent degree-five pair:",
      1 << len(edges), bad)
assert not bad and tight == [(0,9), (2,8)]

# Only the independent anchor profile remains. In an incident repair
# at distance j, exactly j anchor vertices survive; only one is marked.
surviving_j = [j for j in range(1,h+1)
               if 9-j-1 <= 5 and (j == 1 or 9-j <= 5)]
print("independent equality anchor: feasible incident-repair distances:", surviving_j)
assert not surviving_j
```
