```python
from functools import cache
from itertools import combinations
from importlib.util import find_spec
from pathlib import Path
from shutil import which
from math import comb

print("Executables:", {s: which(s) for s in
      ("gap", "sage", "dreadnaut", "nauty-labelg", "labelg", "bliss")})
print("Python modules:", {s: find_spec(s) is not None for s in
      ("sage", "libgap", "igraph", "pynauty", "networkx", "pysat")})
print("Catalogue hints in working directory:",
      [p.name for p in Path.cwd().iterdir()
       if any(s in p.name.lower() for s in ("trans", "graph", "gap", "catalog", "orb", ".g6"))])
print("Standard GAP data locations:",
      [str(p) for p in map(Path, ("/usr/share/gap", "/usr/local/share/gap",
                                  "/opt/homebrew/share/gap")) if p.is_dir()])

# Benchmark: vertex 2*i+b is twin b of the i-th lexicographic 2-subset.
pairs = list(combinations(range(5), 2))
n = 20
full = (1 << n) - 1
A = [sum(1 << j for j in range(n)
         if i//2 != j//2 and set(pairs[i//2]).intersection(pairs[j//2]))
     for i in range(n)]
u, v = 0, 2
edge = (1 << u) | (1 << v)
assert all(a.bit_count() == 12 for a in A) and A[u] & (1 << v)

@cache
def p(s):
    if not s:
        return 1
    x = s & -s
    rest = s ^ x
    nbr = rest & A[x.bit_length()-1]
    total = 0
    while nbr:
        y = nbr & -nbr
        total += p(rest ^ y)
        nbr ^= y
    return total

bad = closure = rooted = witness = 0
min_before = min_after = 10**9
argmin = None
for vertices in combinations(range(n), 10):
    s = sum(1 << i for i in vertices)
    before, exterior = p(s), p(full ^ s)
    bad += before == 0
    closure += exterior > 0 and before == 0
    min_before = min(min_before, before)
    if s & edge == edge:
        rooted += 1
        after = before - p(s ^ edge)
        witness += exterior > 0 and before > 0 and after == 0
        if after < min_after:
            min_after, argmin = after, (vertices, before, p(s ^ edge), exterior)
assert rooted == comb(18, 8)
print("T(5)[independent twins]:", dict(halves=comb(20,10), unmatchable=bad,
      closure_failures=closure, min_p=min_before, edge=(u,v), rooted=rooted,
      deletion_witnesses=witness, min_after=min_after,
      minimizing_example_S_pS_pSminusUV_pExterior=argmin))
```
