```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import gcd

import networkx as nx
import numpy as np

TARGET = 33
stats = Counter()
seen_patterns = set()

# r(v) = |D intersect (D+v)|. If every nonzero r(v) <= 2, a
# multiply placed hole has size <= 2. An anchored pair has at most
# two blocks, each with <= 1+5+10 such holes; the four subsets of
# the pair occur in both. Thus <= 28, unless a private hole forces
# a 32-hole star. With no pair in any hole, the bound is 1+|D-D| <= 22.
def generate(n, units):
    pool = set()
    divisors = [v for v in range(1, n) if n % v == 0]

    def add(points):
        d = tuple(sorted({x % n for x in points}))
        if len(d) == 5:
            pool.add(d)

    for v in divisors:
        # Scale a difference with r(v) >= 3 to gcd(v,n).
        order = n // v
        if order == 2:
            # At least two full 2-cycles. Every unit fixes v, so
            # the offset of the second cycle can be scaled to a divisor.
            for a in divisors:
                if a != v:
                    for b in range(n):
                        add((0, v, a, a+v, b))
            continue

        # In the step-v graph there are 5-r(v) <= 2 path components
        # (isolated points count). Without a full cycle the five points
        # therefore split into runs 4+1 or 3+2, allowing adjacent runs.
        stabilizer = [k for k in units if (k*v) % n == v]
        offsets = set(range(n))
        while offsets:
            a = min(offsets)
            offsets.difference_update((k*a) % n for k in stabilizer)
            add((0, v, 2*v, 3*v, a))
            add((0, v, 2*v, a, a+v))

        # A full 4- or 5-cycle is already covered. A full 3-cycle
        # can have two arbitrary extra points; every unit preserves it.
        if order == 3:
            for a in divisors:
                if a != v and a != 2*v:
                    for b in range(n):
                        add((0, v, 2*v, a, b))
    return pool

def affine_reps(n, units, pool):
    # The least cyclic gap word over all units and rotations is a
    # complete affine invariant. Each gap fits in one byte.
    rows = sorted(pool)
    U = np.array(units, dtype=np.int32)[None, :, None]
    reps = {}
    for start in range(0, len(rows), 256):
        chunk = rows[start:start+256]
        d = np.array(chunk, dtype=np.int32)
        s = np.sort((d[:, None, :] * U) % n, axis=2)
        gaps = np.diff(s, axis=2, append=s[:, :, :1]+n)
        w = gaps[:, :, 0].astype(np.int64)
        for j in range(1, 5):
            w = (w << 8) | gaps[:, :, j]
        best = w.copy()
        for _ in range(4):
            w = ((w & 0xffffffff) << 8) | (w >> 32)
            best = np.minimum(best, w)
        for key, row in zip(best.min(axis=1), chunk):
            reps.setdefault(int(key), row)
    return reps

def search_anchor(n, d, u):
    stats["anchors"] += 1
    ds = set(d)
    blocks = [tuple((x-a) % n for x in d)
              for a in d if (a+u) % n in ds]
    assert len(blocks) >= 2
    # Generate only in anchor blocks, but allow every shift as a witness.
    placements = {p: sum(1 << ((p-x) % n) for x in d)
                  for block in blocks for p in block}
    groups = defaultdict(set)
    for block in blocks:
        subsets = [(0, (1 << n)-1)]
        for p in block:
            subsets += [(h | (1 << p), m & placements[p]) for h, m in subsets]
        for h, m in subsets:
            assert m
            if m & (m-1):
                groups[m].add(h)
    weights = {m: len(holes) for m, holes in groups.items()}
    initial = sum(weights.values())
    stats["largest_initial_weight"] = max(stats["largest_initial_weight"], initial)
    if initial < TARGET:
        return
    stats["initial_weight_ge_33"] += 1
    while weights:
        kept = {m: w for m, w in weights.items()
                if sum(z for k, z in weights.items() if k & m) >= TARGET}
        if len(kept) == len(weights):
            break
        weights = kept
    if not weights:
        return
    stats["exact_clique_calls"] += 1
    graph = nx.Graph()
    graph.add_nodes_from((m, {"weight": w}) for m, w in weights.items())
    graph.add_edges_from((m, k) for m, k in combinations(weights, 2) if m & k)
    clique, weight = nx.max_weight_clique(graph, weight="weight")
    stats["largest_searched_clique"] = max(stats["largest_searched_clique"], weight)
    if weight < TARGET:
        return

    chosen = [h for m in clique for h in sorted(groups[m])][:TARGET]
    holes = [frozenset(i for i in range(n) if (h >> i) & 1) for h in chosen]
    translates = [{(x+t) % n for x in d} for t in range(n)]
    assert len(set(holes)) == TARGET
    witnesses = Counter()
    for i, h in enumerate(holes):
        for k in holes[i:]:
            t = next(t for t, block in enumerate(translates) if h | k <= block)
            witnesses[t] += 1
    assert sum(witnesses.values()) == TARGET*(TARGET+1)//2
    print("VERIFIED HIT", "n", n, "D", d, "anchor", (0, u),
          "holes", [sorted(h) for h in holes],
          "witness_counts", sorted(witnesses.items()),
          "density", Fraction(TARGET, 2**n), "star", Fraction(32, 2**n),
          flush=True)
    raise SystemExit

I, J, K = np.array(list(combinations_with_replacement(range(5), 3))).T
L, R = np.triu_indices(len(I), 1)
for n in range(5, 217):
    units = [k for k in range(1, n) if gcd(k, n) == 1]
    reps = affine_reps(n, units, generate(n, units))
    if n <= 14:
        brute = set()
        for tail in combinations(range(1, n), 4):
            d = (0,) + tail
            mult = Counter((x-y) % n for x in d for y in d if x != y)
            if max(mult.values()) >= 3:
                brute.add(d)
        assert reps.keys() == affine_reps(n, units, brute).keys()
    stats["affine_shapes_with_overlap_ge_3"] += len(reps)

    # Equality of labelled three-sums determines equality of all
    # x_i-x_j-x_k placement shifts, by moving terms across the equals
    # sign. It also determines point and anchor-difference equalities
    # by padding both sides with the same label. The empty hole is
    # always compatible, independently of the ambient modulus.
    rows = list(reps.values())
    for start in range(0, len(rows), 256):
        chunk = rows[start:start+256]
        dmat = np.array(chunk, dtype=np.int32)
        sums = (dmat[:, I] + dmat[:, J] + dmat[:, K]) % n
        sigs = np.packbits(sums[:, L] == sums[:, R], axis=1)
        for d, sig in zip(chunk, sigs):
            key = sig.tobytes()
            if key in seen_patterns:
                continue
            seen_patterns.add(key)
            mult = Counter((x-y) % n for x in d for y in d if x != y)
            assert max(mult.values()) >= 3
            for u, count in mult.items():
                # Translating {0,-u} by u gives {0,u}, including 2u=0.
                if count >= 2 and 2*u <= n:
                    search_anchor(n, d, u)
    if n in (25, 50, 100, 150, 200, 216):
        print("through", n, "three-sum patterns", len(seen_patterns),
              dict(stats), flush=True)
print("COMPLETE: no 33-hole family for 5 <= n <= 216")
```
