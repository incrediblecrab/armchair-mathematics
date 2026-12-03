```python
from collections import Counter
import networkx as nx

n, k = 18, 4
layouts = [
    ((0,), (6,), 0, (0, 1)),
    ((0, 8), (4, 13), 0, (0, 1)),
    ((0, 6, 13), (3, 10, 16), 6, (8, 9)),
]

def interval(start, length):
    return sum(1 << ((start + j) % n) for j in range(length))

def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

for extra, missing, duplicate, witness_cols in layouts:
    starts = [s for s in range(n)
              for _ in range(1 + (s in extra) - (s in missing))]
    short = [interval(s, 5) for s in starts]
    sixth = [1 << ((s + 5) % n) for s in starts]
    base_cols = [sum(1 << i for i in range(n) if short[i] >> j & 1)
                 for j in range(n)]
    extra_cols = [sum(1 << i for i in range(n) if sixth[i] >> j & 1)
                  for j in range(n)]

    # Only a row whose sixth column lies outside C can change containment.
    lower = {}
    tight = []
    for a in range(n):
        for size in range(5, n):
            C = interval(a, size)
            base = sum(1 << i for i in range(n) if not (short[i] & ~C))
            boundary = sum(1 << i for i in indices(base) if sixth[i] & ~C)
            need = base.bit_count() - (size - k)
            if need > 0:
                lower[boundary] = max(lower.get(boundary, 0), need)
            if 0 <= need <= boundary.bit_count():
                tight.append((base, boundary, need))

    constraints = tuple(lower.items())
    dup_rows = [i for i, s in enumerate(starts) if s == duplicate]
    witness_mask = sum(1 << j for j in witness_cols)
    counts = Counter()
    for longs in range(1 << n):
        if any((longs & b).bit_count() < need for b, need in constraints):
            continue
        counts["expansion"] += 1
        rows = [short[i] | (sixth[i] if longs >> i & 1 else 0)
                for i in range(n)]
        cols = [b | (e & longs) for b, e in zip(base_cols, extra_cols)]
        assert min(c.bit_count() for c in cols) >= 5
        high = [j for j, c in enumerate(cols) if c.bit_count() > 5]
        high_mask = sum(1 << j for j in high)
        forced = [r & high_mask if longs >> i & 1 else 0
                  for i, r in enumerate(rows)]

        for base, boundary, need in tight:
            removed = longs & boundary
            if removed.bit_count() != need:
                continue
            inside = base ^ removed
            for j in high:
                cover = cols[j] & inside
                if cover and not (cover & (cover - 1)):
                    forced[cover.bit_length() - 1] &= ~(1 << j)

        x = max(dup_rows, key=lambda i: rows[i].bit_count())
        if forced[x] & witness_mask == witness_mask:
            counts["specified_pair_forced"] += 1
        used = 0
        for f in forced:
            if f & (f - 1) or used & f:
                break
            used |= f
        else:
            counts["disjoint"] += 1
            G = nx.Graph()
            G.add_nodes_from(range(2 * n))
            for i, r in enumerate(rows):
                allowed = r if longs >> i & 1 else r & high_mask
                if forced[i]:
                    allowed &= forced[i]
                G.add_edges_from((i, n + j) for j in indices(allowed))
            M = nx.algorithms.bipartite.maximum_matching(G, top_nodes=range(n))
            if len(M) == 2 * n:
                counts["extends"] += 1
                if counts["extends"] == 1:
                    print("CANDIDATE starts, long-row mask, matched columns:",
                          starts, longs, [M[i] - n for i in range(n)], flush=True)

    print("extra", extra, "missing", missing, "assignments", 1 << n,
          "expansion", counts["expansion"],
          "specified_pair_forced", counts["specified_pair_forced"],
          "disjoint", counts["disjoint"], "extends", counts["extends"],
          "duplicate_start", duplicate, "witness_columns", witness_cols,
          "minimum_length_column_degrees",
          tuple(base_cols[j].bit_count() for j in witness_cols), flush=True)
```
