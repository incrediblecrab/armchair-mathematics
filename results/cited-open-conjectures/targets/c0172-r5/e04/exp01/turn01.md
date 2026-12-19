```python
from functools import lru_cache
from itertools import combinations
from collections import Counter
from pysat.solvers import Minisat22

@lru_cache(None)
def disks(b, k):
    # Boundary 0,...,b-1 in order. Peel the triangle on edge (b-1,0).
    if b == 2:
        return ((),) if k == 0 else ()
    out = []
    for p in range(1, b-1):
        for j in range(k+1):
            left = disks(p+1, j)
            right = disks(b-p, k-j)
            if not left or not right:
                continue
            L = list(range(p+1)) + list(range(b, b+j))
            R = list(range(p,b)) + list(range(b+j,b+k))
            ls = [tuple(tuple(L[x] for x in t) for t in s) for s in left]
            rs = [tuple(tuple(R[x] for x in t) for t in s) for s in right]
            out.extend(((0,p,b-1),) + a + d for a in ls for d in rs)
    if k:
        for s in disks(b+1, k-1):
            if not any(0 in t and b-1 in t for t in s):
                out.append(((0,b,b-1),) + s)
    return tuple(out)

def glue(b, k, sector):
    # Global labels: hub 0, middles 1..3, outer seam endpoints 4..6.
    faces = []
    nxt = 7
    for i in range(3):
        j = (i+1) % 3
        M = {0:0, 1:1+i, 2:4+i, b-2:4+j, b-1:1+j}
        for v in range(b+k):
            if v not in M:
                M[v] = nxt
                nxt += 1
        faces.extend(tuple(M[v] for v in t) for t in sector)
    adj = [set() for _ in range(nxt)]
    for t in faces:
        for u,v in combinations(t,2):
            adj[u].add(v)
            adj[v].add(u)
    # A doubled chord along a seam is not a simple disk.
    if sum(map(len,adj))//2 != 3*nxt - 3 - 3*(b-4):
        return None
    return adj

pairs = tuple(combinations(range(4),2))
def X(v,c):
    return 4*v+c+1

def formula(adj):
    clauses = []
    for v, N in enumerate(adj):
        clauses.append([X(v,c) for c in range(4)])
        clauses.extend([-X(v,a),-X(v,b)] for a,b in pairs)
        if len(N) in (2,3):
            clauses.extend([-X(i,c),-X(j,c)] for i,j in combinations(N,2)
                           for c in range(4))
        elif len(N) >= 4:
            # At least three colors iff every pair of colors meets phi(N).
            clauses.extend([X(i,c) for i in N for c in ab] for ab in pairs)
    return clauses

def test(s, adj, pattern):
    if not s.solve(assumptions=[X(v,c) for v,c in enumerate(pattern,1)]):
        return False
    model = set(s.get_model())
    col = [next(c for c in range(4) if X(v,c) in model) for v in range(len(adj))]
    assert tuple(col[1:4]) == pattern
    assert all(len({col[u] for u in N}) >= min(3,len(N)) for N in adj)
    return True

totals = Counter()
for b in (5,6,7):
    for k in range(4):
        row = Counter()
        for sector in disks(b,k):
            row["sectors"] += 1
            adj = glue(b,k,sector)
            if adj is None:
                continue
            row["simple"] += 1
            with Minisat22(bootstrap_with=formula(adj)) as s:
                if test(s,adj,(0,1,2)):
                    row["rainbow"] += 1
                    continue
                patterns = [p for p in ((0,0,0),(0,0,1),(0,1,0),(0,1,1))
                            if test(s,adj,p)]
            row["blocked"] += 1
            print("HIT", "b,k", (b,k), "patterns", patterns,
                  "hub neighbors", sorted(adj[0]), "sector faces", sector, flush=True)
        totals.update(row)
        print("ROW", b,k,dict(row),flush=True)
print("TOTAL",dict(totals))
```
