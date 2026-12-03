```python
from itertools import combinations
from collections import defaultdict

# Six colors suffice for these local certificates. For a triple root A,
# retain A and three outside colors, including all outside colors of the
# proposed second large mask. Projection preserves the pair constraints.
Q = frozenset(range(6))
masks = [frozenset(B) for j in range(4) for B in combinations(Q, j)]
def near(X, Y, Z):  # endpoints at distance two, unique midpoint Z
    U = X | Y
    return len(U) <= 2 or (len(U) == 3 and Z <= U)
def far(X, Y):      # endpoints have no common forest neighbor
    return len(X | Y) <= 2
def show(X):
    return "".join(map(str, sorted(X))) or "-"

# An unequal adjacent double pair A,B anchors its whole double-mask tree.
# On the A side of the edge, any other vertex has distance two from B
# through A, or has distance >=3 from B. The B side is symmetric.
A = frozenset((0, 1))
for B in (frozenset((0, 2)), frozenset((2, 3))):
    allowed = [X for X in masks if len(X) == 2 and
               (near(X, B, A) or far(X, B))]
    print("double anchor", show(A), show(B), "possible further masks on A side:",
          [show(X) for X in allowed])
    assert all(X <= A | B for X in allowed)

# A triple root r forces every vertex within distance two. Every vertex
# at distance two, AND its midpoint, must have mask contained in A.
# So all colors outside A occur on leaf neighbors of r.
A = frozenset((0, 1, 2))
bad = [(X,Z) for X in masks for Z in masks if near(A,X,Z)
       and (not X <= A or not Z <= A)]
print("distance-two exceptions at triple root:", len(bad))
assert not bad

# If r has >=2 neighbors and one neighbor has a large mask B, every
# other neighbor has mask X compatible with B through r. Overestimate
# support by taking the union of ALL such X, even mutually incompatible ones.
bounds = defaultdict(list)
for B in masks:
    if len(B) < 2:
        continue
    options = [X for X in masks if near(B, X, A)]
    if options:
        support = A.union(B, *options)
        bounds[len(B), len(B-A)].append(len(support-A))
    else:
        bounds[len(B), len(B-A)].append(-1)
print("(neighbor size, outside colors) -> maximum possible outside support;",
      "-1 means no second neighbor")
print({key:max(vals) for key,vals in sorted(bounds.items())})
assert max(map(max,bounds.values())) < 3

# If the second large mask X is at distance two instead, any outside
# leaf Y lies on a different branch (its mask cannot be a midpoint's).
# X and Y are then distance three apart.
bad = [(X,Y) for X in masks if len(X) >= 2 and X <= A
       for Y in masks if Y-A and far(X,Y)]
print("distance-two large masks compatible with an outside leaf:", len(bad))
assert not bad

# For a tree on just two vertices, if r has triple A, adding rb for
# b in A needs its only tree neighbor in the common s-clique. That
# neighbor must see b and every core vertex outside A.
options = [B for B in masks if all(B <= A-{b} for b in A)]
print("two-vertex triple-root tree, possible opposite masks:", [show(B) for B in options])
assert options == [frozenset()]
```
