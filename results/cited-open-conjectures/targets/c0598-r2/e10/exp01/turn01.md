```python
from collections import Counter
from pathlib import Path
from importlib.util import find_spec
from shutil import which
import networkx as nx

print("catalog candidates:", sorted(str(p) for p in Path(".").glob("*")
      if p.is_file() and p.suffix in {".g6", ".s6", ".gz", ".xz", ".npz", ".pkl", ".cpp", ".py"})[:80])
print("tools:", {t: which(t) for t in ("geng", "nauty-geng", "labelg", "nauty-labelg", "c++")})
print("modules:", {t: find_spec(t) is not None for t in ("pynauty", "igraph", "pysat")})

def bits(m):
    while m:
        v = m & -m
        yield v.bit_length()-1
        m ^= v

def extend(A, mask):
    n = len(A)
    return [s | (((mask >> i) & 1) << n) for i,s in enumerate(A)] + [mask]

def has_p6(A):
    def dfs(v, avail, k):
        ns = avail & A[v]
        if k == 5:
            return bool(ns)
        return any(dfs(w, avail & ~A[v], k+1) for w in bits(ns))
    return any(dfs(v, ((1 << len(A))-1) ^ (1 << v), 1) for v in range(len(A)))

def one_mobile_wins(A, nr):
    # Robber confined to the first nr vertices. Cop may use every listed route.
    full = (1 << nr)-1
    closed = [s | (1 << i) for i,s in enumerate(A)]
    near = [list(bits(s)) for s in closed]
    replies = [s & full for s in closed[:nr]]
    W = [s & full for s in closed]
    while full not in W:
        good = [sum(1 << r for r,s in enumerate(replies) if not (s & ~w)) for w in W]
        nxt = W.copy()
        for i,ns in enumerate(near):
            for j in ns:
                nxt[i] |= good[j]
        if W == nxt:
            return False
        W = nxt
    return True

# h is an internal maximum-degree vertex. With g,h guarding, the robber
# must have a hard component C of H-N_H[h]. For d_H(h)=8,7,6 its
# order is at most 5,6,7 respectively. Test every unlabelled such C
# and every footprint into C of a single neighbor x of h.
atlas = nx.graph_atlas_g()
for n in range(4,8):
    count = Counter()
    histogram = Counter()
    for G in atlas:
        if len(G) != n or not nx.is_connected(G):
            continue
        A = [sum(1 << j for j in G[i]) for i in range(n)]
        if has_p6(A) or one_mobile_wins(A,n):
            continue
        count["hard_C"] += 1
        viable = 0
        for s in range(1,1 << n):
            X = extend(A,s)
            # h sees x and misses C.
            if has_p6(extend(X,1 << n)):
                continue
            count["path_ok"] += 1
            if one_mobile_wins(X,n):
                count["cop_pruned"] += 1
            else:
                viable += 1
                histogram[s.bit_count()] += 1
        if viable:
            count["attachable_C"] += 1
    print("order", n, dict(count), "surviving nonempty footprints by size", sorted(histogram.items()), flush=True)
```
