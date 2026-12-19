```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
import networkx as nx

# Recompute the path sizes. At a shared head, x_i+x_{i+1} <= 11;
# at a shared tail, (12-x_i)+(12-x_{i+1}) <= 11.
def path_sizes(xs=()):
    if len(xs) == 7:
        yield xs
        return
    i = len(xs)
    for x in range(1, 12):
        if (i == 0 and x < 3) or (i == 6 and 12-x < 3):
            continue
        if i and ((i % 2 and xs[-1]+x > 11) or
                  (not i % 2 and xs[-1]+x < 13)):
            continue
        yield from path_sizes(xs+(x,))
print("forced path sizes", list(path_sizes()))

# Independent check before contraction, with every labeling of the small tree.
# The last witness needs 3 columns W containing c3. Outside the 9 witness
# rows are five rows Z, excluding r3. All edges entering W must come from Z,
# with the sole exception r3-c3. Keep f as a mandatory edge.
def mask(xs):
    return sum(1 << x for x in xs)

@cache
def leaf_z(h):
    out = Counter()
    for zz in combinations([i for i in range(14) if i != 3], 5):
        z = mask(zz)
        hi, lo = z & 255, z & ~255
        if h & ~(z | (1 << 3)) or h.bit_count()+lo.bit_count() < 5:
            continue
        # The fixed low-low matching uses rows 8,9 and columns 7,8.
        low_partners = sum(not (fixed & ~z) and
                           fixed.bit_count()+hi.bit_count() >= 4
                           for fixed in (1 << 8, 1 << 9, 0, 0, 0, 0, 0))
        out[hi, lo.bit_count(), low_partners] += 1
    return out

tree_counts = Counter()
peaks = defaultdict(Counter)
eligible_z = Counter()
surviving_rectangles = Counter()
for edges in combinations(product(range(4), range(4, 7)), 6):
    t = nx.Graph()
    t.add_nodes_from(range(7))
    t.add_edges_from(edges)
    if not nx.is_tree(t):
        continue
    leaves = [v for v in t if t.degree(v) == 1]
    if len(leaves) > 3:
        continue
    if len(leaves) == 2:
        name = "P7"
    else:
        center, = [v for v in t if t.degree(v) == 3]
        name = str(tuple(sorted(nx.shortest_path_length(t, center, v)
                                for v in leaves)))
    tree_counts[name] += 1
    H = [3, 6, 12, 8] + [mask(4+i for i,j in edges if j == c)
                           for c in range(4, 7)]
    for a,b in product(range(8), range(7)):
        if H[b] & (1 << a):
            continue
        G = H.copy()
        G[b] |= 1 << a
        peak = -1
        for (hi, nlo, low_partners), ways in leaf_z(G[3]).items():
            # A second high column must fit all its mandatory neighbors
            # and have room for degree >=5. Relax the exceptional 6 to 5.
            p = low_partners + sum(not (h & ~hi) and h.bit_count()+nlo >= 5
                                   for j,h in enumerate(G) if j != 3)
            peak = max(peak, p)
            eligible_z[name] += ways
            surviving_rectangles[name] += ways*p*(p-1)//2
        peaks[name][peak] += 1

for name in sorted(tree_counts):
    assert sum(peaks[name].values()) == 43*tree_counts[name]
    print(name, "labeled trees", tree_counts[name],
          "max eligible partner columns per (tree,f)", dict(sorted(peaks[name].items())),
          "eligible five-row sets", eligible_z[name],
          "three-column witnesses (relaxed)", surviving_rectangles[name])
print("TOTAL labeled (tree,f)", 43*sum(tree_counts.values()),
      "eligible five-row sets", sum(eligible_z.values()),
      "three-column witnesses (relaxed)", sum(surviving_rectangles.values()))
```
