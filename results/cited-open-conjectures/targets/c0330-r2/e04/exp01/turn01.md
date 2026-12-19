```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from collections import Counter, defaultdict
import networkx as nx

# C = 0,...,5; I = 6,...,11. Bit j represents the j-th seven-set.
T = list(combinations(range(12), 7))
ALL = (1 << len(T)) - 1
support = {
    e: sum(1 << j for j, t in enumerate(T) if e[0] in t and e[1] in t)
    for e in combinations(range(12), 2)
}

def levels(edges):
    z, o, t = ALL, 0, 0
    for e in edges:
        b = support[e]
        z, o, t = z & ~b, (o & ~b) | (z & b), (t & ~b) | (o & b)
    return z, o, t

# Start from one atlas representative per C-isomorphism type. Allow all
# distinct row labelings because the incidence search will reorder the rows.
bases = defaultdict(list)
types = Counter()
perms = list(permutations(range(6)))
for g in nx.graph_atlas_g():
    p = g.number_of_edges()
    if len(g) != 6 or p > 5:
        continue
    types[p] += 1
    es = tuple(g.edges())
    images = {
        tuple(sorted((min(a[u], a[v]), max(a[u], a[v])) for u, v in es))
        for a in perms
    }
    for edges in sorted(images):
        deg = tuple(sum(i in e for e in edges) for i in range(6))
        z, o, t = levels(edges)
        bases[p].append((deg, z, z | o, o, t, edges))

row_edges = {
    (i, r): tuple((i, 6+j) for j in range(6) if r >> j & 1)
    for i in range(6) for r in range(64)
}
row_levels = {k: levels(es) for k, es in row_edges.items()}

@lru_cache(None)
def next_rows(cells, degree):
    # Within each class of identical column prefixes put the ones at the
    # low-bit end. This enumerates column-sorted incidence matrices.
    out = []
    for r in range(64):
        if r.bit_count() != degree:
            continue
        if any((r & g) & ((r & g) + (g & -g)) for g in cells):
            continue
        split = tuple(h for g in cells for h in (g & r, g & ~r) if h)
        out.append((r, split))
    return out

tested, free, saturated = Counter(), Counter(), Counter()
max_tight = defaultdict(lambda: -1)
max_repaired = defaultdict(lambda: -1)
examples = {}
matrices = 0

def search(d, choices):
    rows = []
    def visit(i, cells, common, z, o, t):
        global matrices
        if i == 6:
            if common:  # an I vertex has degree six
                return
            matrices += 1
            cross = None
            for m, cz, czo, co, ct, internal in choices:
                tested[m] += 1
                if (z & czo) or (o & cz):
                    continue
                free[m] += 1
                tight = (z & ct) | (o & co) | (t & cz)
                nt = tight.bit_count()
                max_tight[m] = max(max_tight[m], nt)
                # A tight seven-set witnesses exactly two edge deletions.
                if 2 * nt <= max_repaired[m] and 2 * nt < m:
                    continue
                if cross is None:
                    cross = tuple(e for j, r in enumerate(rows)
                                  for e in row_edges[j, r])
                edges = internal + cross
                repaired = sum(bool(tight & support[e]) for e in edges)
                if repaired > max_repaired[m]:
                    max_repaired[m] = repaired
                    examples[m] = edges
                if repaired == m:
                    saturated[m] += 1
            return
        for r, split in next_rows(cells, d[i]):
            if i and d[i] == d[i-1] and r < rows[-1]:
                continue
            rz, ro, rt = row_levels[i, r]
            rows.append(r)
            visit(i+1, split, common & r, z & rz, (z & ro) | (o & rz),
                  (z & rt) | (o & ro) | (t & rz))
            rows.pop()
    visit(0, (63,), 63, ALL, 0, 0)

# Every C vertex needs >=2 I-neighbors. Sort rows by decreasing cross
# degree. Among equal degrees, a lexicographically minimal row-mask tuple
# under row/column permutations has increasing masks AND sorted columns.
for asc in combinations_with_replacement(range(2, 6), 6):
    d = asc[::-1]
    q = sum(d)
    choices = []
    for p in range(max(0, 25-q), min(5, 27-q)+1):
        for deg, z, zo, o, t, edges in bases[p]:
            if all(a+b <= 5 for a, b in zip(d, deg)):
                choices.append((p+q, z, zo, o, t, edges))
    if choices:
        search(d, choices)

# Independent scalar check on each extremal example, directly from the
# missing-edge definition. Print witnesses if a counterexample exists.
print("C types by internal edge count:", sorted(types.items()))
print("cross matrices with compatible C choices:", matrices)
print("m | configurations | copy-free | max tight sets | max repaired | saturated")
for m in (25, 26, 27):
    print(m, tested[m], free[m], max_tight[m], max_repaired[m], saturated[m])
    edges = examples[m]
    assert len(set(edges)) == len(edges) == m
    inside = [tuple(e for e in edges if e[0] in s and e[1] in s) for s in T]
    witnesses = {e: s for s, es in zip(T, inside) if len(es) == 2 for e in es}
    assert min(map(len, inside)) >= 2 and len(witnesses) == max_repaired[m]
    print("  maximizing example:", edges)
    print("  min seven-set edges:", min(map(len, inside)),
          "unrepaired:", sorted(set(edges)-witnesses.keys()))
    if len(witnesses) == m:
        print("  certificate:", witnesses)
```
