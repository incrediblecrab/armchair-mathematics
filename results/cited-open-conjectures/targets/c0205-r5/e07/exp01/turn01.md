```python
from collections import Counter
from itertools import combinations
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

def build(k, m):
    # Bag order X_1,Y_1,...,X_m,Y_m; labels 0,...,k-1.
    def X(i, j): return 2 * (i - 1) * k + j
    def Y(i, j): return X(i, j) + k
    n = 2 * k * m
    A = {(b*k+j, b*k+t) for b in range(2*m)
         for j in range(k) for t in range(k) if j != t}
    for i in range(1, m+1):
        for j in range(k):
            A.add((X(i,j), Y(i,j)))
            for t in (i-1, i+1):
                if 1 <= t <= m:
                    A.add((Y(i,j), X(t,j)))
    left = {(Y(1,j), X(1,(j+1) % k)) for j in range(k)}
    right = {(Y(m,j), X(m,j)) for j in range(k)}
    A |= left | right
    A.remove((X(m-1,0), Y(m-1,0)))
    A.remove((Y(m,0), X(m,0)))
    A |= {(X(m-1,0), X(m,0)), (Y(m,0), Y(m-1,0))}
    B = left | {(Y(m,j), X(m,j)) for j in range(1,k)}
    B |= {(Y(m-1,0), X(m,0)), (Y(m,0), X(m-1,0))}
    return n, A, B

def degrees(n, A):
    out, inn = [0]*n, [0]*n
    for u,v in A:
        out[u] += 1
        inn[v] += 1
    return out, inn

def split(n, A):
    arcs = [(v,n+v) for v in range(n)] + [(n+u,v) for u,v in A]
    rows, cols = zip(*arcs)
    return csr_matrix((np.ones(len(arcs), dtype=np.int32), (rows,cols)),
                      shape=(2*n, 2*n))

def walk(adj, live, root):
    seen = todo = 1 << root
    while todo:
        b = todo & -todo
        todo ^= b
        new = adj[b.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

def deletion_audit(n, k, A):
    out, inn = [0]*n, [0]*n
    for u,v in A:
        out[u] |= 1 << v
        inn[v] |= 1 << u
    full = (1 << n) - 1
    tested = bad = 0
    for r in range(k):
        for S in combinations(range(n),r):
            live = full ^ sum(1 << v for v in S)
            root = (live & -live).bit_length()-1
            tested += 1
            bad += walk(out,live,root) != live or walk(inn,live,root) != live
    return tested, bad

print("k m | n arcs q h heavy_path | root_flow_min | sigma:count | "
      "dispensable_matches_B | (k,k) before/after")
for k,m in [(3,4),(3,5),(3,8),(3,12),(4,4),(4,7),(5,4),(6,5),(8,4)]:
    n,A,B = build(k,m)
    out,inn = degrees(n,A)
    q = sum(out[u] == inn[v] == k for u,v in A)
    heavy = {(u,v) for u,v in A if out[u] > k and inn[v] > k}
    adj = [0]*n
    for u,v in heavy:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    full = (1 << n)-1
    path = (all(not (out[v] > k and inn[v] > k) for v in range(n))
            and walk(adj,full,0) == full
            and Counter(a.bit_count() for a in adj) == {1:2, 2:n-2})

    core = A-B
    M = split(n,core)
    # X_1 is an intact bidirected k-clique. Some root survives any k-1
    # deletions; disjoint paths both ways to every nonroot suffice.
    root_min = min(maximum_flow(M,n+u,v).flow_value
                   for r in range(k) for t in range(k,n)
                   for u,v in ((r,t),(t,r)))
    M = split(n,A)
    sigma = {}
    for u,v in sorted(A):
        lo,hi = M.indptr[n+u:n+u+2]
        ix = lo + int(np.searchsorted(M.indices[lo:hi],v))
        assert M.indices[ix] == v
        M.data[ix] = 0
        sigma[u,v] = int(maximum_flow(M,n+u,v).flow_value)
        M.data[ix] = 1
    disp = {e for e,s in sigma.items() if s >= k}
    co,ci = degrees(n,core)
    b0 = sum(a == b == k for a,b in zip(out,inn))
    b1 = sum(a == b == k for a,b in zip(co,ci))
    print(k,m,"|",n,len(A),q,len(heavy),path,"|",root_min,"|",
          dict(sorted(Counter(sigma.values()).items())),"|",disp == B,
          "|",b0,b1,flush=True)
    if disp != B:
        print("unexpected/missing:",sorted(disp-B),sorted(B-disp))
    if (k,m) == (3,4):
        print("  degree pairs (out,in):",dict(Counter(zip(out,inn))))
        print("  dispensable arcs (zero-based vertex IDs):",sorted(disp))
        print("  (deletion sets tested, failures): original",
              deletion_audit(n,k,A),"simultaneous deletion",deletion_audit(n,k,core))
        failures = {e:deletion_audit(n,k,A-{e})[1] for e in A}
        core_failures = {e:deletion_audit(n,k,core-{e})[1] for e in core}
        print("  per-arc histogram {number of failing deletion sets: arcs}:",
              dict(sorted(Counter(failures.values()).items())))
        print("  exhaustive dispensable set agrees:",
              {e for e,t in failures.items() if t == 0} == disp,
              "; dispensable arcs after simultaneous deletion:",
              sum(t == 0 for t in core_failures.values()),flush=True)
```
