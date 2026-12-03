```python
from collections import Counter, defaultdict
from itertools import combinations
import networkx as nx
from pysat.formula import IDPool
from pysat.solvers import Solver

def trees(n):
    return [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)

# Order-independent obstruction 1. In an all-double-mask tree, fix a root
# with mask A. Every color outside A must occur within distance 2 of the
# root: at larger distance a pair's mask union cannot exceed 2. Thus support
# >=5 has a connected witness on <=1+2*3=7 vertices with all masks double.
double_max = defaultdict(int)
double_shapes = Counter()
for h in range(1, 8):
    for T in trees(h):
        dist = dict(nx.all_pairs_shortest_path_length(T))
        diam = nx.diameter(T)
        double_shapes[h] += 1
        root = min(T, key=lambda x: (-T.degree(x), x))
        order = list(nx.bfs_tree(T, root))
        masks = {}
        def grow(i, used):
            if i == h:
                double_max[h, diam] = max(double_max[h, diam], used)
                return
            x = order[i]
            for new in range(3):
                fresh = ((1 << new) - 1) << used
                for old in combinations(range(used), 2-new):
                    M = fresh | sum(1 << b for b in old)
                    masks[x] = M
                    ok = True
                    # An initial BFS segment is a subtree, so the intermediate
                    # vertex of every assigned distance-two pair is assigned.
                    for y in order[:i]:
                        u = M | masks[y]
                        if dist[x][y] >= 3 and u.bit_count() > 2:
                            ok = False
                            break
                        if dist[x][y] == 2 and u.bit_count() > 2:
                            z, = set(T[x]) & set(T[y])
                            if u.bit_count() != 3 or masks[z] & ~u:
                                ok = False
                                break
                    if ok:
                        grow(i+1, used+new)
                    del masks[x]
        grow(0, 0)
print("All-double masks, unbounded core: h, tree shapes, maximum support by diameter")
for h in sorted(double_shapes):
    print(h, double_shapes[h], {d:v for (n,d),v in sorted(double_max.items()) if n==h})

# Obstruction 2. Suppose a vertex r misses three core colors, a different
# vertex y misses at least two, and total support is >=6. Keep the three
# colors of r and three outside, including every outside color of y. Project
# all masks to these six colors. This preserves the pair constraints and the
# sizes at r and y. The triple forces the whole forest within distance 2 of
# r. Keep the paths to y and witnesses for the three outside colors: <=9
# vertices. If this leaves only two vertices, keep a third when available.
def triple_test(T, r):
    P = IDPool()
    B = range(6)
    m = {x:[P.id() for _ in B] for x in T}
    C = [[m[r][b] if b<3 else -m[r][b]] for b in B]
    C.extend([m[x][b] for x in T] for b in B)
    for x in T:
        C.extend([-m[x][b] for b in A] for A in combinations(B,4))
    for x,y in combinations(T, 2):
        if T.has_edge(x,y):
            continue
        mid = set(T[x]) & set(T[y])
        cap = 3 if mid else 2
        u = [P.id() for _ in B]
        for a,b,v in zip(m[x],m[y],u):
            C.extend(([-a,v],[-b,v],[a,b,-v]))
        C.extend([-u[b] for b in A] for A in combinations(B,cap+1))
        if mid:
            z, = mid
            for A in combinations(B,3):
                for b in set(B)-set(A):
                    C.append([-u[d] for d in A]+[u[b],-m[z][b]])
    with Solver(name="g4", bootstrap_with=C) as S:
        if not S.solve():
            return 0,0
        # Does there exist any second vertex of mask size >=2?
        witnesses = []
        for x in T:
            if x == r:
                continue
            for a,b in combinations(m[x],2):
                w = P.id()
                S.add_clause([-w,a])
                S.add_clause([-w,b])
                witnesses.append(w)
        S.add_clause(witnesses)
        return 1, int(S.solve())

print("Triple root: h, root placements, covered placements, placements allowing a second >=2 mask")
for h in range(2,10):
    tested = covered = second = 0
    for T in trees(h):
        for r,ecc in nx.eccentricity(T).items():
            if ecc <= 2:
                tested += 1
                a,b = triple_test(T,r)
                covered += a
                second += b
    print(h, tested, covered, second)
```
