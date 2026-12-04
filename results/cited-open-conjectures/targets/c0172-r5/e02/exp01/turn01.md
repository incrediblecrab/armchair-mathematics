```python
from itertools import product, combinations
from functools import reduce, lru_cache
from operator import or_
from collections import Counter
import numpy as np

def edge(u, v):
    return tuple(sorted((u, v)))

def edges(faces):
    return {edge(u, v) for f in faces for u, v in combinations(f, 2)}

def adj(E, n):
    N = [set() for _ in range(n)]
    for u, v in E:
        assert u != v
        N[u].add(v)
        N[v].add(u)
    return N

def seen(N, c, v):
    return reduce(or_, (1 << c[w] for w in N[v]), 0)

def valid(N, c, v):
    return seen(N, c, v).bit_count() >= min(3, len(N[v]))

I = range(3)
Q = (0, 2, 4)
A = (1, 3, 5)
B = (6, 7, 8)
S = (9, 10, 11)
X = (12, 13, 14)
U = (15, 16, 17)
M = (18, 19, 20)
H = 21
rim = tuple(range(6))
cycle = {edge(i, (i+1) % 6) for i in rim}

# Explicit collar reconstruction; verify it against both logged controls.
F = []
for i in I:
    j = (i+1) % 3
    F += [(A[i-1], Q[i], B[i]), (Q[i], A[i], S[i]),
          (A[i], B[i], S[i]), (B[i], Q[i], S[i]),
          (B[i], A[i], X[i]), (X[i], A[i], B[j])]
E = edges(F)
N = adj(E, 15)
outer = {edge(B[i], X[i]) for i in I} | {edge(X[i], B[(i+1)%3]) for i in I}
inc = Counter(e for f in F for e in edges([f]))
assert {e for e in inc if inc[e] == 1} == outer | cycle
assert max(inc.values()) == 2

core = set(cycle)
for i in I:
    j = (i+1) % 3
    p = (U[i], M[i], U[j], Q[j], A[i], Q[i])
    core.update(edge(p[t], p[(t+1)%6]) for t in rim)
    ds = [(1,5),(1,4),(2,4)] if i == 1 else [(1,5),(2,5),(3,5)]
    core.update(edge(p[t], p[w]) for t,w in ds)
    core.update(edges([(H,U[i],M[i]), (H,M[i],U[j])]))
assert E & core == cycle
G = adj(E | core, 22)
c = [0]*22
for verts, word in [(U,'300'),(M,'012'),(Q,'221'),(A,'312'),
                    (B,'103'),(S,'000'),(X,'000')]:
    for v, ch in zip(verts, word):
        c[v] = int(ch)
control = Counter(seen(G, c, v).bit_count() for v in range(22))
print("Explicit collar triangles:", F)
print("Known positive control, histogram:", sorted(control.items()), flush=True)
assert control == {3:15, 4:7}
bad = (1,2,2,1,2,1)
def guard_ok(t, b):
    col = t+b
    return all(len({col[w] for w in N[v]}) == 3 for v in S+X)
print("Bad seam: b triples satisfying s only:",
      [b for b in product(range(4), repeat=3)
       if all(len({(bad+b)[w] for w in N[v]}) == 3 for v in S)])
assert not any(guard_ok(bad,b) for b in product(range(4), repeat=3))

# Canonicalize only the seam colors. All assignments of unused colors on
# either side are retained, so masks always refer to the same color labels.
patterns = [t for t in product(range(4), repeat=6)
            if all(t[i] <= 1+max(t[:i], default=-1) for i in rim)]
bits = np.array([1,2,4,8], dtype=np.uint32)
free = bits[np.array(list(product(range(4), repeat=6))).T]
pop = np.array([i.bit_count() for i in range(16)])
R = {}
J = {}
for t in patterns:
    rows = set()
    for b in product(range(4), repeat=3):
        if not guard_ok(t,b):
            continue
        masks = [int(bits[k]) for k in t+b] + list(free)
        def side(v):
            return reduce(or_, (masks[w] for w in N[v]))
        ok = reduce(np.logical_and, (pop[side(v)] >= 3 for v in B))
        packed = reduce(or_, (side(v) << (4*v) for v in rim))
        rows.update(map(int, np.unique(packed[ok])))
    if rows:
        R[t] = rows
        # Exact join compression: a mask of size >=3 accepts every cap mask.
        J[t] = {tuple(15 if m.bit_count() >= 3 else m
                      for i in rim for m in [(z >> (4*i)) & 15]) for z in rows}
satrow = (15,)*6
print("Canonical seam patterns / supported / supported with saturated row:",
      len(patterns), len(R), sum(satrow in r for r in J.values()))
print("Exact collar rows / min-max per supported seam / join-compressed rows:",
      sum(map(len,R.values())), (min(map(len,R.values())),max(map(len,R.values()))),
      sum(map(len,J.values())), flush=True)

@lru_cache(None)
def disks(p, k, first):
    # Peel the unique triangle incident with closing edge p[-1]--p[0].
    if len(p) == 2:
        return ((),) if k == 0 else ()
    out = []
    for i in range(1,len(p)-1):
        tri = (p[0],p[i],p[-1])
        for a in range(k+1):
            for l in disks(p[:i+1],a,first):
                for r in disks(p[i:],k-a,first+a):
                    out.append((tri,)+l+r)
    if k:
        for rest in disks(p+(first,),k-1,first+1):
            if all(not (p[0] in f and p[-1] in f) for f in rest):
                out.append(((p[0],p[-1],first),)+rest)
    return tuple(out)

@lru_cache(None)
def joins(t, masks):
    return satrow in J[t] or any(
        all((a|b).bit_count() >= 3 for a,b in zip(row,masks)) for row in J[t])

for k in (0,1):
    stats = []
    skipped = 0
    for fs in disks(rim,k,6):
        D = edges(fs)
        if (E & {e for e in D if max(e)<6}) != cycle:
            skipped += 1
            continue
        P = adj(D,6+k)
        total = accept = accepting_seams = 0
        for t in patterns:
            rows = set()
            for inside in product(range(4), repeat=k):
                col = t+inside
                if all(valid(P,col,v) for v in range(6,6+k)):
                    rows.add(tuple(seen(P,col,v) for v in rim))
            total += len(rows)
            count = sum(joins(t,row) for row in rows) if t in R else 0
            accept += count
            accepting_seams += bool(count)
        stats.append((total,accept,accepting_seams))
        if not accept:
            print("EMPTY JOIN, k, cap faces:", k, fs, flush=True)
    print("k, disks, skipped, empty:", k,len(stats),skipped,sum(x[1]==0 for x in stats))
    print("Ranges: exact cap rows, joinable cap rows, joinable seam patterns:",
          [(min(col),max(col)) for col in zip(*stats)], flush=True)
```
