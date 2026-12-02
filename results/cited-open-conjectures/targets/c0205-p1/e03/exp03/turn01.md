```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np
from scipy.optimize import linear_sum_assignment

n = 10
V = range(n)
full = (1 << n) - 1
pc = np.array([x.bit_count() for x in range(full + 1)], dtype=np.uint8)
bits = np.array([1 << j for j in V], dtype=np.uint16)
sub = np.flatnonzero((pc > 0) & (pc <= 7))
with_row = [sub[(sub & (1 << i)) != 0] for i in V]
idx = np.arange(n)

def interval(start, length):
    return sum(1 << ((start + t) % n) for t in range(length))

def all_unions(rows):
    b, r = rows.shape
    u = np.zeros((b, 1 << r), dtype=np.uint16)
    for i in range(r):
        h = 1 << i
        u[:, h:2*h] = u[:, :h] | rows[:, i:i+1]
    return u

def certify(rows, match, forced):
    # Vertices are row indices; column match[j] contracts to vertex j.
    out = [sum(1 << j for j in V if i != j and rows[i] & (1 << match[j]))
           for i in V]
    indeg = [sum(bool(x & (1 << j)) for x in out) for j in V]
    bad = [i for i in V if out[i].bit_count() == indeg[i] == 3]
    deletions = [s for s in range(full + 1) if s.bit_count() <= 2]

    def reach(adj, s, i):
        seen = todo = 1 << i
        while todo:
            b = todo & -todo
            todo ^= b
            new = adj[b.bit_length()-1] & ~(seen | s)
            seen |= new
            todo |= new
        return seen

    assert len(deletions) == 56
    assert all(reach(out, s, i) == full ^ s
               for s in deletions for i in V if not s & (1 << i))
    removable, witnesses = [], []
    for i in V:
        for j in V:
            if not out[i] & (1 << j):
                continue
            adj = out.copy()
            adj[i] ^= 1 << j
            for s in deletions:
                if s & ((1 << i) | (1 << j)):
                    continue
                x = reach(adj, s, i)
                if not x & (1 << j):
                    witnesses.append((i, j, s, x))
                    break
            else:
                removable.append((i, j))
    assert set(removable) == {(i, j) for i in V for j in V
                              if i != j and forced[i] & (1 << match[j])}
    print("  out_masks", out, "strong_deletion_cases", len(deletions),
          "vertices_33", bad, "critical_arcs", len(witnesses),
          "removable_arcs", removable)
    if not bad and not removable:
        print("  COUNTEREXAMPLE: (tail,head,deleted_mask,reachable_mask)", witnesses)

for m in (5, 6):
    r = n - m
    starts = list(combinations_with_replacement(V, m))
    longs = np.array([[interval(j, 5) for j in z] for z in starts], dtype=np.uint16)
    lu = all_unions(longs)
    counts, min33, minrem, best = Counter(), Counter(), Counter(), {}
    for ss in combinations(V, r):
        rotations = {tuple(sorted((j+t) % n for j in ss)) for t in V}
        if ss != min(rotations):
            continue
        weight = len(rotations)  # Long starts still range over every multiset.
        short = np.array([interval(j, 4) for j in ss], dtype=np.uint16)
        su = all_unions(short[None, :])[0]
        counts["enumerated"] += weight * len(longs)
        for a in range(0, len(longs), 128):
            ll = longs[a:a+128]
            u = (lu[a:a+len(ll), :, None] | su).reshape(len(ll), 1024)
            valid = np.flatnonzero(np.all(pc[u[:, sub]] >= pc[sub] + 3, axis=1))
            if not len(valid):
                continue
            counts["expanding"] += weight * len(valid)
            u = u[valid]
            rows = np.column_stack((np.broadcast_to(short, (len(valid), r)), ll[valid]))
            tight = pc[u] == pc + 3
            forced = rows.copy()
            for i, t in enumerate(with_row):
                private = rows[:, i:i+1] & ~u[:, t ^ (1 << i)]
                marked = np.bitwise_or.reduce(np.where(tight[:, t], private, 0), axis=1)
                forced[:, i] &= ~marked
            for k, v in enumerate(valid):
                adj = (rows[k, :, None] & bits) != 0
                f = (forced[k, :, None] & bits) != 0
                low = (idx[:, None] < r) & (adj.sum(axis=0) == 4)
                nf = int(f.sum())
                if (f.sum(axis=0) <= 1).all() and (f.sum(axis=1) <= 1).all():
                    counts["forced_is_partial_matching"] += weight

                # Ten selected entries: coefficient 11 gives exact lexicographic costs.
                for mode, cost in (("minimal", 11*(~f) + low),
                                   ("no33", 11*low + (~f))):
                    _, p = linear_sum_assignment(np.where(adj, cost, 1000))
                    assert adj[idx, p].all()
                    rem = nf - int(f[idx, p].sum())
                    pairs = int(low[idx, p].sum())
                    if mode == "minimal" and rem == 0:
                        min33[pairs] += weight
                        score = pairs
                    elif mode == "no33" and pairs == 0:
                        minrem[rem] += weight
                        score = rem
                    else:
                        continue
                    if mode not in best or score < best[mode][0]:
                        best[mode] = (score, ss, starts[a+v], rows[k].tolist(),
                                      p.tolist(), forced[k].tolist())
    assert counts["enumerated"] == {5: 504504, 6: 1051050}[m]
    assert min33[0] == minrem[0]
    print("long_rows", m, "counts", dict(counts))
    print("  minimal_contractions: histogram of minimum (3,3) count per matrix",
          dict(sorted(min33.items())))
    print("  (3,3)-free contractions: histogram of minimum removable arcs per matrix",
          dict(sorted(minrem.items())))
    for mode, (score, ss, ls, rows, p, f) in best.items():
        print(" ", mode, "optimum", score, "short_starts", ss, "long_starts", ls,
              "matched_columns", p, "forced_column_masks", f)
        certify(rows, p, f)
```
