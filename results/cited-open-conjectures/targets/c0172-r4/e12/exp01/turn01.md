```python
from pathlib import Path
from itertools import product, permutations

# A and B are the colors seen at the two endpoints with this ear tip removed.
# They include the opposite endpoint, since the rim edge is retained.
C = range(4)
norm = [0, 0, 0]
for a, b in permutations(C, 2):
    for A, B, old in product(range(16), range(16), C):
        if not (A >> b & 1 and B >> a & 1):
            continue
        def passes(t):
            return min((A | (1 << t)).bit_count(), (B | (1 << t)).bit_count()) >= 3
        if not passes(old):
            continue
        choices = [t for t in C if t != a and t != b and passes(t)]
        norm[len(choices)] += 1
print("passing local contexts by number of normalized choices (0,1,2):", norm)
assert norm[0] == 0

def profile(edges, a, b):
    n = 1 + max(max(e) for e in edges)
    N = [set() for _ in range(n)]
    for i, j in edges:
        N[i].add(j)
        N[j].add(i)
    pairs = set()
    for rest in product(C, repeat=n - 2):
        c = (a, b) + rest
        masks = [sum(1 << x for x in {c[j] for j in ns}) for ns in N]
        if all(masks[i].bit_count() >= min(3, len(N[i])) for i in range(2, n)):
            pairs.add(tuple(masks[:2]))
    return pairs

tri = [(0, 1), (0, 2), (1, 2)]
bases = [[(0, 1)], tri, tri + [(0, 3), (1, 3), (2, 3)],
         tri + [(0, 3), (2, 3)], tri + [(1, 3), (2, 3)]]
for i, E in enumerate(bases):
    checks = 0
    for a, b, t in permutations(C, 3):
        P = profile(E, a, b)
        if i:
            assert any(A >> t & B >> t & 1 for A, B in P)
            checks += 1
    print("basis", i, "pairs at 00,01:", len(profile(E,0,0)), len(profile(E,0,1)),
          "normalized joint tip demands passed:", checks)

import shutil
print("local executables:", {k: shutil.which(k) for k in ("plantri", "g++", "clang++", "geng")})
files = sorted(p for p in Path(".").iterdir() if not p.name.startswith("."))
print("workspace entries:", [(p.name, p.stat().st_size if p.is_file() else "dir") for p in files[:100]])
```

