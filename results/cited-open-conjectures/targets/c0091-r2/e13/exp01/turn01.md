```python
from pathlib import Path
from shutil import which
from importlib.util import find_spec
from itertools import product
from collections import Counter
import networkx as nx

print("generators/compilers:", {s: which(s) for s in (
    "snarkhunter", "genreg", "minibaum", "geng", "nauty-geng",
    "labelg", "nauty-labelg", "shortg", "plantri", "gcc", "g++")})
print("canonical-labelling modules:", {s: bool(find_spec(s)) for s in (
    "pynauty", "igraph", "sage", "rustworkx")})
print("local census/generator files:", [
    (str(p), p.stat().st_size) for p in Path.cwd().glob("**/*")
    if p.is_file() and (p.suffix.lower() in (
        ".g6", ".s6", ".scd", ".d6", ".gz", ".xz", ".zst", ".c", ".so", ".a")
        or any(s in p.name.lower() for s in ("cubic", "genreg", "nauty", "snarkhunter")))
][:100])

# Exact bridge-side certificate: enumerate equality partitions, not labelled palettes.
F = nx.from_graph6_bytes(b"FFqbG")
n = len(F)
prev = [[u for u in F[v] if u < v] for v in range(n)]
c = [-1]*n
hist = Counter()
def visit(v, k):
    if v == n:
        hist[sum(len({c[u] for u in F[w]}) == 2 for w in F if F.degree(w) == 3)] += 1
        return
    for a in range(k+1):
        if all(c[u] != a for u in prev[v]):
            c[v] = a
            visit(v+1, max(k, a+1))
visit(0, 0)
print("FFqbG edges:", sorted(F.edges()), "proper partitions by satisfied cubic vertices:", sorted(hist.items()))
assert sum(hist.values()) == 83 and hist[6] == 0

# Check the gap reduction for every labelled four-colour local context on
# the opposite shore. Count choices surviving deletion of boundary type 0123.
K = range(4)
ports = [(p,i,j) for p,i,j in product(K, repeat=3) if p != i and p != j]
def missing(p,i,j):
    return [x for x in K if x != p and len({i,j,x}) == 2]
H = Counter()
for a,b in product(ports, repeat=2):
    X,Y = missing(*a),missing(*b)
    assert len(X) == len(Y) == 2
    H[sum(len({a[0],b[0],x,y}) < 4 for x,y in product(X,Y))] += 1
print("distinct-port gap reduction: surviving assignments / labelled contexts:", sorted(H.items()))
assert sum(H.values()) == 1296 and H[0] == 0
```
