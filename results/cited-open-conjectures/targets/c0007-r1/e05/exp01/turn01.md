```python
from itertools import combinations
from math import comb, factorial
from time import monotonic
import numpy as np

start = monotonic()
labels = range(5)
blue = tuple(tuple((a-b) % 5 in (0, 1, 4) for b in labels) for a in labels)
walk = (0, 8, 1, 7, 2, 6, 3, 5, 4)
edges = tuple(zip(walk, walk[1:]))
print("F =", (3*3*9-5*3+1)//2-2*9+5,
      "balanced orders before symmetry =", factorial(20)//factorial(4)**5)

# In the projection (b-1,b,b+1), only the two outer types are red to one another.
words = []
for mid in combinations(range(12), 4):
    free = sorted(set(range(12))-set(mid))
    for end in combinations(free, 4):
        w = [0]*12
        for i in mid:
            w[i] = 1
        for i in end:
            w[i] = 2
        words.append(w)
W = np.array(words, dtype=np.int8)
del words
good = np.ones(len(W), dtype=bool)
for s in combinations(range(12), 9):
    hit = np.ones(len(W), dtype=bool)
    for i, j in edges:
        hit &= np.abs(W[:, s[i]]-W[:, s[j]]) != 2
    good &= ~hit
W = W[good]
print("AP9-free three-class projections:", len(W), "of", len(good), flush=True)

# For each of the five projections, keep a bitset of compatible complete words.
def bits(v):
    return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")

mask = [[bits(W[:, i] == c) for c in range(3)] for i in range(12)]
active = [(1 << len(W))-1]*5
affected = [[((c+1) % 5, 0), (c, 1), ((c-1) % 5, 2)] for c in labels]
lp, rp = [0]*5, [11]*5
L, R, rem = [], [], [4]*5  # R is stored in decreasing vertex order.

def forced(left, right, remaining):
    # After an outer alternating prefix ending at x, either clique
    # {x-1,x} or {x,x+1} in the unplaced middle can finish the path.
    tail = [remaining[x]+max(remaining[(x-1)%5], remaining[(x+1)%5])
            for x in labels]
    odd = [1]*len(left)
    if any(1+tail[x] >= 9 for x in left):
        return True
    for z in right:
        even = 0
        for i, x in enumerate(left):
            if blue[x][z]:
                old = odd[i]
                if even:
                    odd[i] = max(old, even+1)
                    if odd[i]+tail[x] >= 9:
                        return True
                even = max(even, old+1)
        if even and even+tail[z] >= 9:
            return True
    return False

def certificate(w):
    ij = list(combinations(range(20), 2))
    red = lambda i, j: not blue[w[i]][w[j]]
    tri = sum(red(i,j) and red(i,k) and red(j,k)
              for i,j,k in combinations(range(20), 3))
    ap = sum(all(not red(s[i],s[j]) for i,j in edges)
             for s in combinations(range(20), 9))
    return hex(sum(int(red(i,j)) << t for t,(i,j) in enumerate(ij))), tri, ap

class Witness(Exception):
    pass

nodes, projection_cuts, path_cuts = [0]*21, [0]*21, [0]*21
leaf_count = 0

def search(d, reflected_fixed):
    global leaf_count
    nodes[d] += 1
    if nodes[d] % 4096 == 0 and monotonic()-start > 260:
        raise TimeoutError
    if d == 20:
        leaf_count += 1
        w = L + R[::-1]
        # An AP9 has five low vertices and four high vertices.
        if not any(forced(w[:i], w[i:][::-1], [0]*5) for i in range(5, 17)):
            cert = certificate(w)
            assert cert[1:] == (0,0)
            raise Witness((w, cert))
        return
    left = d % 2 == 0
    side, pos, step = (L, lp, 1) if left else (R, rp, -1)
    for c in labels:
        if not rem[c] or (d == 0 and c != 0):
            continue
        # The first distinct type exposed after 0 can be normalized by c -> -c.
        if not reflected_fixed and c in (3,4):
            continue
        updates = [(b, active[b], active[b] & mask[pos[b]][role])
                   for b,role in affected[c]]
        if not all(new for _,_,new in updates):
            projection_cuts[d+1] += 1
            continue
        rem[c] -= 1
        side.append(c)
        if forced(L, R, rem):
            path_cuts[d+1] += 1
        else:
            for b,old,new in updates:
                active[b] = new
                pos[b] += step
            search(d+1, reflected_fixed or c != 0)
            for b,old,new in updates:
                active[b] = old
                pos[b] -= step
        side.pop()
        rem[c] += 1

try:
    search(0, False)
except Witness as e:
    print("WITNESS (order, (red mask, triangles, AP9s)):", e.args[0],
          "denominators:", comb(20,3), comb(20,9))
except TimeoutError:
    print("PARTIAL SEARCH; no exclusion claimed")
else:
    print("EXHAUSTED: no avoiding balanced pentagon order")
print("live nodes by depth:", nodes)
print("projection cuts by depth:", projection_cuts)
print("forced path cuts by depth:", path_cuts)
print("complete orders requiring all-cut test:", leaf_count)
```
