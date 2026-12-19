```python
from itertools import combinations, islice
from math import comb
import networkx as nx
import numpy as np

seeds = [
    (10, b"W?????T?BUdwG??GC?E}cvsr^Re}eE}fB~??oDwF}_?^w??", 823),
    (11, b"Y?????????????~~~~v~{~~b~}F~{F~{B~}?~~_F~{?^~o?~~_?~~_??", 156),
]

def orders(n):
    p = tuple(range(n))
    yield None, p
    for a, b, c in combinations(range(n + 1), 3):
        yield (a, b, c), p[:a] + p[b:c] + p[a:b] + p[c:]

def path_counts(red, perms, ell):
    # x[:,i,j] counts inward completions starting with the blue edge (i,j).
    p = np.asarray(perms)
    blue = np.triu(~red[p[:, :, None], p[:, None, :]], k=1)
    x = blue.astype(np.int32)
    for length in range(3, ell + 1):
        if (ell - length) % 2 == 0:
            # Next vertex v is strictly between i and j, attached to j.
            sums = np.cumsum(x[:, ::-1, :], axis=1, dtype=np.int32)[:, ::-1, :]
        else:
            # Next vertex v is strictly between i and j, attached to i.
            sums = np.cumsum(x, axis=2, dtype=np.int32)
        x = (sums - x) * blue
    return x.sum(axis=(1, 2), dtype=np.int64)

for ell, g6, baseline in seeds:
    G = nx.from_graph6_bytes(g6)
    n = len(G)
    red = nx.to_numpy_array(G, nodelist=range(n), dtype=bool)
    assert path_counts(red, [tuple(range(n))], ell)[0] == baseline
    # Every blue ell-clique contributes one AP in every ordering.
    clique_masks = {
        sum(1 << v for v in S)
        for C in nx.find_cliques(nx.complement(G)) if len(C) >= ell
        for S in combinations(C, ell)
    }
    floor = np.array([sum(not ((mask >> d) & 1) for mask in clique_masks)
                      for d in range(n)])
    best = None
    tested = zero = at_floor = 0
    peak = 0
    it = orders(n)
    while batch := list(islice(it, 16)):
        children = []
        deleted = []
        for _, p in batch:
            for i, d in enumerate(p):
                children.append(p[:i] + p[i+1:])
                deleted.append(d)
        values = path_counts(red, children, ell)
        assert np.all(values >= floor[deleted])
        if tested == 0:
            print("n", n, "unreordered counts after deleting each original label:",
                  values[:n].tolist(), flush=True)
        tested += len(values)
        zero += int((values == 0).sum())
        at_floor += int((values == floor[deleted]).sum())
        peak = max(peak, int(values.max()))
        idx = int(values.argmin())
        if best is None or values[idx] < best[0]:
            best = (int(values[idx]), batch[idx // n][0], deleted[idx], children[idx])

    minimum, cuts, d, p = best
    assert tested == n * (1 + comb(n+1, 3))
    # Independent verifier: enumerate increasing tuples of positions, not DP states.
    R = red[np.ix_(p, p)].tolist()
    walk = [i//2 if i % 2 == 0 else ell-1-i//2 for i in range(ell)]
    edges = list(zip(walk, walk[1:]))
    direct_AP = sum(all(not R[t[a]][t[b]] for a, b in edges)
                    for t in combinations(range(n-1), ell))
    direct_tri = sum(R[a][b] and R[a][c] and R[b][c]
                     for a, b, c in combinations(range(n-1), 3))
    assert (direct_tri, direct_AP) == (0, minimum)
    print(dict(source="regenerated, not published", ell=ell,
               orders=1+comb(n+1, 3), order_deletion_pairs=tested,
               path_count_range=(minimum, peak), zeros=zero,
               blue_clique_floor_range=(int(floor.min()), int(floor.max())),
               pairs_attaining_their_clique_floor=at_floor,
               best_swap_half_open_cuts=cuts, deleted_original_label=d,
               best_order_zero_based=p, independent_counts=(direct_tri, direct_AP),
               best_red_matrix=["".join("1" if e else "0" for e in row) for row in R]),
          flush=True)
```
