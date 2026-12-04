```python
from collections import Counter
from importlib.util import find_spec
from pathlib import Path
from shutil import which
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="randic-b4-"))
print("workspace:", work)
print("canonical-label and compiler tools:",
      {x: which(x) for x in ("g++", "clang++", "labelg", "nauty-labelg", "geng", "bliss")})
print("Python backends:",
      {x: find_spec(x) is not None for x in ("pynauty", "igraph", "rustworkx", "rdkit")})

def tree_key(adj, D):
    def rooted(v, p):
        return tuple(sorted(rooted(w, v) for w in adj[v] if w != p))
    a = D // 2
    if D % 2 == 0:
        return rooted(a, -1)
    return tuple(sorted((rooted(a, a+1), rooted(a+1, a))))

def reduced(adj):
    for v, ns in enumerate(adj):
        if len(ns) == 2:
            continue
        for w in ns:
            p, u, length = v, w, 1
            while len(adj[u]) == 2:
                p, u = u, next(z for z in adj[u] if z != p)
                length += 1
            if length > 3:
                return False
    return True

counts = Counter()
with (work / "trees.txt").open("x") as f:
    # A diameter path has at most four vertices off it. Every branch
    # on it needs a different off-path vertex, hence at most five
    # reduced segments on the path and diameter at most 15.
    for D in range(1, 16):
        path = tuple(tuple(w for w in (v-1, v+1) if 0 <= w <= D)
                     for v in range(D+1))
        layer = [(path, tuple(range(D+1)), tuple(range(D, -1, -1)))]
        for extra in range(5):
            n = D+1+extra
            b = n - 2*((D+1)//2)
            if b > 4:
                break
            nxt = {}
            for adj, da, db in layer:
                if reduced(adj):
                    edges = [(v,w) for v,ns in enumerate(adj) for w in ns if v<w]
                    print(n, *(x for e in edges for x in e), file=f)
                    counts[b] += 1
                if b == 4:
                    continue
                for v in range(n):
                    if max(da[v], db[v]) >= D:
                        continue
                    a = list(adj)
                    a[v] += (n,)
                    a.append((v,))
                    a = tuple(a)
                    key = tree_key(a, D)
                    if key not in nxt:
                        nxt[key] = (a, da+(da[v]+1,), db+(db[v]+1,))
            layer = nxt.values()
print("rank-0 reduced predecessors by b:", sorted(counts.items()))
print("seed file:", work / "trees.txt")
```
