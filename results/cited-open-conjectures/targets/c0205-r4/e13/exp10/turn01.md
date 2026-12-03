```python
from collections import Counter
from itertools import combinations
import networkx as nx

def high_block(n):
    paths = ["RCRCR"] * 2 + ["CRCRC"] * 2 if n == 20 else ["RCRC"] * 6
    used = {"R": 0, "C": 0}
    edges = []
    for path in paths:
        vertices = []
        for side in path:
            vertices.append(used[side])
            used[side] += 1
        for i in range(len(path) - 1):
            x, y = vertices[i:i+2]
            edges.append((x, y) if path[i] == "R" else (y, x))
    assert used["R"] == used["C"] == n // 2
    return edges

def pure_bound(m, edges):
    # A pure row shore A contains only high rows. Write H(A) and K(A)
    # for its high- and low-column neighborhoods, respectively.
    # Strong 5-connectivity gives |N(T)| >= |T|+5 for 0<|T|<=m:
    # contract the mixed matching and delete the external neighbors.
    H = [0] * (1 << m)
    lower = [0] * (1 << m)
    row = [sum(1 << c for i, c in edges if i == r) for r in range(m)]
    col = [sum(1 << r for r, j in edges if j == c) for c in range(m)]
    for A in range(1, 1 << m):
        bit = A & -A
        r = bit.bit_length() - 1
        H[A] = H[A ^ bit] | row[r]
        lower[A] = max(A.bit_count(), 5 + A.bit_count() - H[A].bit_count())
        if A == bit:
            lower[A] = max(lower[A], 7 - row[r].bit_count())
    # K(T) is contained in K(A) for every T contained in A.
    for i in range(m):
        bit = 1 << i
        for A in range(1 << m):
            if A & bit:
                lower[A] = max(lower[A], lower[A ^ bit])

    options = []
    for A in range(1, 1 << m):
        # A critical shore is tight: before deleting the sole crossing
        # entry it has exactly |A|+5 neighbors.
        cap = A.bit_count() + 5 - H[A].bit_count()
        if not lower[A] <= cap <= m:
            continue
        for c, C in enumerate(col):
            hits = A & C
            if hits.bit_count() == 1:
                options.append((hits.bit_length() - 1, c, A, cap))

    compatible = nx.Graph()
    compatible.add_nodes_from(range(len(options)))
    for i, j in combinations(range(len(options)), 2):
        r, c, A, a = options[i]
        s, d, B, b = options[j]
        if (r, c) == (s, d) or (c == d and A & B):
            continue  # distinct entries; shared-head row shores are disjoint
        # Both witnesses must use the SAME mixed block. Their pools
        # overlap on at least K(A intersect B).
        if lower[A | B] <= a + b - lower[A & B]:
            compatible.add_edge(i, j)
    hist = Counter(map(len, nx.find_cliques(compatible)))
    return len(options), sorted(Counter(z[3] for z in options).items()), \
        sorted(hist.items()), max(hist, default=0)

for n in (20, 24):
    m = n // 2
    E = high_block(n)
    light_count = len(E) - m  # subtract high-row total from low-column total
    assert light_count == 6
    row_info = pure_bound(m, E)
    col_info = pure_bound(m, [(c, r) for r, c in E])
    pure_max = row_info[-1] + col_info[-1]
    print("n =", n, "heavy entries =", len(E))
    print("pure rows: (options, pool sizes, maximal clique sizes, bound)", row_info)
    print("pure cols: (options, pool sizes, maximal clique sizes, bound)", col_info)

    # A cover of <=4 low-low entries' endpoints would disconnect the
    # low-row vertices from the low-column vertices after its deletion.
    # Thus the light graph has a matching of size >=5 by Koenig's theorem.
    # At n=24 relabel five disjoint edges to the diagonal; try EVERY
    # possible position of the remaining entry, not just matchings.
    fixed = {(i, i) for i in range(5)}
    lights = ([{(i, i) for i in range(6)}] if n == 20 else
              [fixed | {(i, j)} for i in range(m) for j in range(m)
               if (i, j) not in fixed])
    bounds = Counter()
    for L in lights:
        dr = Counter(i for i, j in L)
        dc = Counter(j for i, j in L)
        # For a mixed shore pair, U=selected low rows and V=selected
        # low columns are both nonempty. Their expansion bounds sum to
        # |U|+|V|+10. Available high neighbors plus all six light edges
        # give this exact same upper bound since the shores total n-4.
        # Thus each light edge ij has i in U or j in V. In the first
        # case assign the heavy entry to its head, a high nonneighbor of
        # i; otherwise assign it to its tail, a high nonneighbor of j.
        # Shared-end shore disjointness makes these assignments injective.
        mixed_max = min(n - (6 - dr[i]) - (6 - dc[j]) for i, j in L)
        bounds[mixed_max] += 1
    print("mixed upper bound -> number of normalized light placements:", sorted(bounds.items()))
    print("pure witnesses required >=", len(E) - max(bounds),
          "; pure witnesses possible <=", pure_max,
          "; simultaneous family excluded =", pure_max + max(bounds) < len(E))
```
