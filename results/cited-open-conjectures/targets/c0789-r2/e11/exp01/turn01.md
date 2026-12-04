```python
from itertools import combinations_with_replacement, permutations, product
from collections import Counter
import numpy as np

def dot(x, y):
    return sum(a*b for a, b in zip(x, y))

# Nonnegative H entries are at most floor(sqrt(40)) = 6.
shapes = [h for h in combinations_with_replacement(range(7), 7)
          if sum(h) == 14 and dot(h, h) == 40]
rows = sorted({p for h in shapes for p in permutations(h)})
J = tuple(range(1, 8))
counts = Counter()
for h in rows:
    for a in product(*(range(-x, x+1, 2) for x in h)):
        if dot(a, a) == 16:
            counts[(-dot(a, J)) % 15] += 1
print("H shapes:", shapes)
print("H rows:", len(rows), "admissible (H,A) per d=1..7:", [counts[d] for d in J])

# H*1=14*1 and H H^T=14I+26J imply H^T*1=14*1 and
# H^T H=14I+26J, so columns have the same possible shapes as rows.
assert all(sum(x % 2 for x in h) == 4 for h in shapes)
# Two row odd-supports meet evenly, hence in at least 2 positions.
# Each row has total intersection 4*(4-1)=12 with the six others,
# so all intersections are 2. The complementary triples therefore
# form the unique Steiner triple system on 7 points. Relabel columns
# and order rows provisionally; the actual distance labels come later.
supports = [tuple((r & j).bit_count() % 2 for j in J) for r in J]
groups = [[h for h in rows if tuple(x % 2 for x in h) == s] for s in supports]
groups_np = [np.array(g, dtype=np.int16) for g in groups]
def mask(seq):
    return sum(1 << int(i) for i in np.flatnonzero(seq))

adj = {}
for i in range(7):
    for j in range(i+1, 7):
        adj[i,j] = [mask(v) for v in (groups_np[i] @ groups_np[j].T == 26)]
depth = [0]*8
shape_counts = Counter()
first = []
def search(chosen, dom):
    i = len(chosen)
    depth[i] += 1
    if i == 7:
        H = tuple(groups[j][t] for j,t in enumerate(chosen))
        shape_counts[tuple(sorted(shapes.index(tuple(sorted(h))) for h in H))] += 1
        if not first:
            first.extend(H)
        return
    opts = dom[0]
    while opts:
        b = opts & -opts
        opts ^= b
        t = b.bit_length()-1
        nxt = [dom[j-i] & adj[i,j][t] for j in range(i+1,7)]
        if all(nxt):
            search(chosen+(t,), nxt)
search((), [(1 << len(g))-1 for g in groups])
print("fixed parity pattern, forward-checked nodes by depth:", depth)
print("H solutions by sorted row shape indices:", sorted(shape_counts.items()))
print("first H:", first)
```
