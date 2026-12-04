```python
from itertools import combinations, permutations, product
from collections import Counter
import json, os, shutil

# Binary affine dependency code of nine distinct heavy parities of affine rank 5.
# Its dimension is 3; its seven nonzero words have even weight at least 4.
# Represent the code by the multiset of nine rows of a 9-by-3 generator.
def gl():
    for a, b, c in permutations(range(1, 8), 3):
        if a ^ b != c:
            yield tuple((a if j & 1 else 0) ^ (b if j & 2 else 0) ^
                        (c if j & 4 else 0) for j in range(8))

GL = list(gl())
def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for tail in compositions(n - i, k - 1):
                yield (i,) + tail

rows_by_shape = []
for m in compositions(9, 8):
    weights = [sum(m[j] for j in range(8) if (j & v).bit_count() & 1)
               for v in range(1, 8)]
    if min(weights) < 4 or any(w & 1 for w in weights):
        continue
    if any(tuple(m[j] for j in g) < m for g in GL):
        continue
    rows_by_shape.append(tuple(j for j in range(8) for _ in range(m[j])))

def marked_reps(rows, two):
    # Every automorphism is a row-type permutation induced by GL(3,2)
    # followed by arbitrary permutations among equal rows.
    aut = [g for g in GL if sorted(g[x] for x in rows) == list(rows)]
    seen = set()
    for i in range(9):
        for j in (range(9) if two else [-1]):
            if i == j:
                continue
            key = min((g[rows[i]], g[rows[j]] if two else -1) for g in aut)
            if key not in seen:
                seen.add(key)
                yield i, j

jobs = []
for shape, rows in enumerate(rows_by_shape):
    for two in (True, False):
        for i, j in marked_reps(rows, two):
            cap = [7] * 9
            cap[i] = 5 if two else 4
            if two:
                cap[j] = 6
            # Normalize three independent rows to I_3; the other six
            # correspond to an affine basis. Put reduced capacities first
            # among the free rows where possible, to narrow later searches.
            triples = [(a,b,c) for a,b,c in combinations(range(9), 3)
                       if 0 not in (rows[a],rows[b],rows[c])
                       and len({rows[a],rows[b],rows[c]}) == 3
                       and rows[a] ^ rows[b] ^ rows[c]]
            free = min(triples, key=lambda tri: (sum(cap[k] for k in tri), tri))
            order = [k for k in range(9) if k not in free] + list(free)
            g = next(g for g in GL if tuple(g[rows[k]] for k in free) == (1,2,4))
            jobs.append(dict(shape=shape, row=[g[rows[k]] for k in order],
                             cap=[cap[k] for k in order], two=int(two)))
with open("packet9_jobs.json", "w") as f:
    json.dump(jobs, f)
print("All distinct-heavy rank-five shapes (no six-fiber restriction yet):")
for s, r in enumerate(rows_by_shape):
    print(s, ''.join(map(str,r)), "marked medium/heavy losses:",
          *(sum(j["shape"] == s and j["two"] == b for j in jobs) for b in (0,1)))
print("Totals:", Counter(j["two"] for j in jobs))
print("Compiler:", shutil.which("g++") or shutil.which("clang++"),
      "working directory:", os.getcwd())
```
