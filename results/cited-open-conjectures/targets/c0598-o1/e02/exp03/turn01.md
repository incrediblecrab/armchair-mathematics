```python
from itertools import permutations, combinations, chain
from collections import Counter
from array import array
import numpy as np

P = [p for p in permutations(range(1, 6))
     if sum(a > b for a, b in combinations(p, 2)) % 2 == 0]
idx = {p: i for i, p in enumerate(P)}
mul = [[idx[tuple(p[j-1] for j in q)] for q in P] for p in P]
inv = [row.index(0) for row in mul]
h = idx[(2, 3, 1, 4, 5)]
conj = [mul[mul[h][x]][inv[h]] for x in range(60)]
orbits, seen = [], {0}
for x in range(1, 60):
    if x in seen:
        continue
    orbit, todo = {x}, [x]
    while todo:
        y = todo.pop()
        for z in (inv[y], conj[y]):
            if z not in orbit:
                orbit.add(z)
                todo.append(z)
    assert not (orbit & seen)
    seen.update(orbit)
    orbits.append(sorted(orbit))
assert len(P) == 60 and len(orbits) == 13 and len(seen) == 60
print("Orbit bit order (least permutation in one-line notation, size):",
      [(''.join(map(str, P[o[0]])), len(o)) for o in orbits], flush=True)

bits = [1 << x for x in range(60)]
ALL = (1 << 60) - 1
rows = [[sum(bits[mul[x][s]] for s in o) for x in range(60)] for o in orbits]

def connected(adj):
    visited = front = 1
    while front and visited != ALL:
        b = front & -front
        new = adj[b.bit_length()-1] & ~visited
        visited |= new
        front = (front ^ b) | new
    return visited == ALL

def has_p7(adj):
    path = [0]
    def extend(t, available, need):
        choices = adj[t] & available
        if not choices:
            return False
        if need == 1:
            path.append((choices & -choices).bit_length()-1)
            return True
        later = available & ~(adj[t] | bits[t])
        if later.bit_count() < need-1:
            return False
        while choices:
            b = choices & -choices
            choices ^= b
            v = b.bit_length()-1
            path.append(v)
            if extend(v, later, need-1):
                return True
            path.pop()
        return False
    if not extend(0, ALL ^ 1, 6):
        return False
    assert len(set(path)) == 7
    assert all(bool(adj[path[i]] & bits[path[j]]) == (j == i+1)
               for i, j in combinations(range(7), 2))
    return True

# Each column tuple represents one distinct unordered cop placement avoiding e.
cols = {}
for r in range(1, 5):
    raw = array('B', chain.from_iterable(combinations(range(1, 60), r)))
    cols[r] = np.frombuffer(raw, dtype=np.uint8).reshape(-1, r).T.astype(np.intp)

def check_covers(adj):
    closed = np.array([adj[x] | bits[x] for x in range(60)], dtype=np.uint64)
    local, global_ = [], []
    local_w = global_w = None
    for r, cc in cols.items():
        union = closed[cc[0]]
        for col in cc[1:]:
            union |= closed[col]
        ok = (union & closed[0]) == closed[0]
        dom = union == np.uint64(ALL)
        local.append(int(np.count_nonzero(ok)))
        global_.append(int(np.count_nonzero(dom)))
        if local[-1] and local_w is None:
            local_w = tuple(map(int, cc[:, np.argmax(ok)]))
        if global_[-1] and global_w is None:
            global_w = tuple(map(int, cc[:, np.argmax(dom)]))
    return local, global_, local_w, global_w

adj = [0]*60
prev = nconn = npath = 0
local_hist, dom_hist, degrees = Counter(), Counter(), Counter()
candidates, closest = [], None
for i in range(1 << 13):
    mask = i ^ (i >> 1)
    if i:
        toggle = rows[(mask ^ prev).bit_length()-1]
        adj = [a ^ b for a, b in zip(adj, toggle)]
    prev = mask
    if not connected(adj):
        continue
    nconn += 1
    if has_p7(adj):
        npath += 1
        continue
    deg = adj[0].bit_count()
    degrees[deg] += 1
    local, global_, lw, gw = check_covers(adj)
    local_hist[len(lw) if lw is not None else ">4"] += 1
    dom_hist[len(gw) if gw is not None else ">4"] += 1
    if not local[3]:
        candidates.append(mask)
    record = (local[3], mask, deg, local, global_, lw, gw)
    if closest is None or record[:2] < closest[:2]:
        closest = record

print("masks, disconnected, connected, connected with P7, connected P7-free:",
      8192, 8192-nconn, nconn, npath, nconn-npath)
print("P7-free counts by degree:", sorted(degrees.items()))
print("Minimum number of nonidentity cops covering N[e]:", dict(local_hist))
print("Minimum number covering all vertices (up to 4):", dict(dom_hist))
print("Masks with no local covering quadruple:", candidates)
print("Fewest local covering quadruples: (count, mask, degree, local counts for 1..4,"
      " global counts for 1..4, first minimum local witness, first minimum global witness):",
      closest)
```
