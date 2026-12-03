```python
from itertools import combinations
from collections import Counter

# Replay the closest enumeration survivor, relabeled so entry i is vertex i.
old_rows = (28, 5, 3, 6, 135, 201, 184, 120)
new_to_old = (1, 5, 6, 0, 2, 3, 4, 7)
index = new_to_old.index
rows = tuple(sum(1 << index(j) for j in range(8) if old_rows[i] >> j & 1)
             for i in new_to_old)
A, B = (0, 1, 2), tuple(map(index, (1, 2, 3)))
L = [(i, j) for i in range(8) for j in range(8) if rows[i] >> j & 1]

def local_bounds(arcs):
    result = []
    for U in range(1, 256):
        incoming, outgoing = set(), set()
        for i, j in arcs:
            if U >> i & 1 and not (U >> j & 1):
                outgoing.add(j)
            if U >> j & 1 and not (U >> i & 1):
                incoming.add(i)
        result += [len(incoming) + sum(U >> a & 1 for a in A),
                   len(outgoing) + sum(U >> b & 1 for b in B)]
    return result

bounds = local_bounds(L)
local_rem = {e for e in L if min(local_bounds([f for f in L if f != e])) >= 3}
print("normalized A, B, lobe row masks:", A, B, rows)
print("histogram of all 510 local bounds:", sorted(Counter(bounds).items()))
print("locally removable:", sorted(local_rem))

# Vertices 8*c+i in copy c; gates 32,33,34. Use only reachability below.
arcs = []
for c in range(4):
    d = 8*c
    arcs.extend((d+i, d+j) for i, j in L)
    arcs.extend((32+i, d+A[i]) for i in range(3))
    arcs.extend((d+B[i], 32+i) for i in range(3))
assert len(set(arcs)) == len(arcs) and all(u != v for u,v in arcs)
N = 35
V = (1 << N)-1
out, inc = [0]*N, [0]*N
for u,v in arcs:
    out[u] |= 1 << v
    inc[v] |= 1 << u
print("augmented lobe degrees (in,out):",
      [(inc[i].bit_count(),out[i].bit_count()) for i in range(8)])
print("gate degrees (in,out):",
      [(inc[i].bit_count(),out[i].bit_count()) for i in range(32,35)])
subs = [(S, V ^ sum(1 << i for i in S))
        for k in range(3) for S in combinations(range(N), k)]

def reach(adj, start, live):
    seen = todo = 1 << start
    while todo:
        b = todo & -todo
        todo ^= b
        fresh = adj[b.bit_length()-1] & live & ~seen
        todo |= fresh
        seen |= fresh
    return seen

passed = Counter()
for S,live in subs:
    start = (live & -live).bit_length()-1
    assert reach(out,start,live) == reach(inc,start,live) == live
    passed[len(S)] += 1
print("full graph strong deletions by size:", sorted(passed.items()))

rem, wit = set(), {}
for u,v in arcs:
    edit = out.copy()
    edit[u] ^= 1 << v
    for S,live in subs:
        if u not in S and v not in S and not (reach(edit,u,live) >> v & 1):
            wit[u,v] = S
            break
    else:
        rem.add((u,v))
assert rem == {(8*c+u,8*c+v) for c in range(4) for u,v in local_rem}
assert len(rem) == 20
for c in range(4):
    for i in range(3):
        live = V ^ sum(1 << (32+j) for j in range(3) if j != i)
        for u,v in ((32+i,8*c+A[i]), (8*c+B[i],32+i)):
            edit = out.copy()
            edit[u] ^= 1 << v
            assert not (reach(edit,u,live) >> v & 1)
print("arcs, critical, removable:", len(arcs), len(wit), len(rem))
print("first-copy critical internal arc -> separator:",
      [(e,wit[e]) for e in L if e in wit])
```
