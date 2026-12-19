```python
from itertools import combinations
from collections import Counter

def edge(x, y):
    return tuple(sorted((x, y)))

def move(F, u, t):
    return frozenset(edge((u*x+t) % 16, (u*y+t) % 16) for x, y in F)

def step(x, y):
    return min((x-y) % 16, (y-x) % 16)

def signed(factors):
    # Gauge the pencil rows to + at the common point, + at the smaller
    # endpoint and - at the larger endpoint of every edge column.
    # A new row is then an orientation of each cycle, independently.
    rows, basis, n = [], {}, 0
    for F in factors:
        adj = [[] for _ in range(16)]
        for x, y in F:
            adj[x].append(y)
            adj[y].append(x)
        assert all(len(a) == 2 for a in adj)
        bits, seen = {}, set()
        for x in range(16):
            if x in seen:
                continue
            n += 1
            prev, cur = x, min(adj[x])
            while True:
                seen.add(prev)
                bits[edge(prev, cur)] = (1 << n) | int(prev > cur)
                if cur == x:
                    break
                a, b = adj[cur]
                prev, cur = cur, (a if b == prev else b)
        for old in rows:
            common = bits.keys() & old.keys()
            assert len(common) == 2
            eq = 1
            for e in common:
                eq ^= bits[e] ^ old[e]
            while eq > 1:
                p = eq.bit_length()
                if p not in basis:
                    basis[p] = eq
                    break
                eq ^= basis[p]
            if eq == 1:
                return False
        rows.append(bits)
    return True

D = frozenset({(0,8), (4,12)})
opts = [[] for _ in range(8)]
for d in range(1,8):
    for i in range(8):
        x, y = edge(i, (i+d) % 8)
        opts[x].append((y, d, i))
target = [1 if i in (0,4) else 2 for i in range(8)]
deg = [0]*8
pick = []
seen = set()
counts, shapes, classes = Counter(), Counter(), Counter()
samples = {}

def visit():
    counts["degree-correct"] += 1
    m = [0]*8
    for y,d,i in pick:
        m[d] += 1
    if sum(a*(a-1) for a in m) != 6:
        return
    masks = [0]*8
    for y,d,i in pick:
        masks[d] |= 1 << i
    for j in (1,2,3,4):
        n = sum((a & ((a << j) | (a >> (8-j)))).bit_count() for a in masks)
        if n != (0 if j == 4 else 1):
            return
    counts["self-compatible"] += 1
    shapes[tuple(sorted(m[1:],reverse=True))] += 1
    F = D | frozenset(edge((i+t)%16, (i+d+t)%16)
                      for _,d,i in pick for t in (0,8))
    trans = [move(F,1,t) for t in range(8)]
    assert len(set(trans)) == 8
    assert all(len(F & G) == 2 for G in trans[1:])
    for d in range(1,8):
        if m[d] != 1:
            continue
        counts["with-fixed-step"] += 1
        if (F,d) in seen:
            continue
        equiv = {(move(F,u,t),step(0,u*d)) for u in range(1,16,2)
                 for t in (0,4)}
        seen.update(equiv)
        fixed = frozenset(edge(i,(i+d)%16) for i in range(16))
        ok = signed([fixed]+trans)
        classes[(tuple(sorted(m[1:],reverse=True)),ok)] += 1
        counts["affine-classes"] += 1
        if ok:
            counts["signable-classes"] += 1
            counts["signable-labeled"] += len(equiv)
            samples.setdefault(tuple(sorted(m[1:], reverse=True)),
                               (d, tuple(sorted((d1,i) for _,d1,i in pick))))

def dfs(x):
    if x == 8:
        visit()
        return
    r = target[x]-deg[x]
    avail = [a for a in opts[x] if deg[a[0]] < target[a[0]]]
    for C in combinations(avail,r):
        for y,_,_ in C:
            deg[y] += 1
        if all(deg[y] <= target[y] for y,_,_ in C):
            pick.extend(C)
            dfs(x+1)
            if r:
                del pick[-r:]
        for y,_,_ in C:
            deg[y] -= 1

dfs(0)
assert len(seen) == counts["with-fixed-step"]
print("Normalized short seeds and marked fixed steps:", dict(counts))
print("Short seed profiles:", dict(shapes))
print("Affine classes by profile and unrestricted signing feasibility:", dict(classes))
print("Signable representatives: (fixed step, seven (step,start mod 8) pairs)", samples)
```
