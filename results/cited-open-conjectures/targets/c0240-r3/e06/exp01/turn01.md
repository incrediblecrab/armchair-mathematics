```python
from collections import Counter
from itertools import combinations
from math import comb
from time import monotonic

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

N = 29
FULL = (1 << N) - 1
INV = [0] + [pow(x, -1, N) for x in range(1, N)]
deadline = monotonic() + 265

def clock():
    if monotonic() >= deadline:
        raise TimeoutError

def rot(x, t):
    return ((x << t) & FULL) | (x >> (N - t))

def reps(d):
    # Every class has a representative containing 0,1. Count its labeled
    # members by double-counting ordered pairs of distinct marked points.
    seen = set()
    for tail in combinations(range(2, N), d - 2):
        A = (0, 1) + tail
        D = 3 + sum(1 << x for x in tail)
        if D in seen:
            continue
        clock()
        orbit = {
            sum(1 << (((x-u)*INV[(v-u) % N]) % N) for x in A)
            for u in A for v in A if u != v
        }
        seen.update(orbit)
        size, rem = divmod(len(orbit)*N*(N-1), d*(d-1))
        assert not rem
        yield A, D, size

def inside(A):
    # True multiplicities for masks containing shift 0: those holes are
    # precisely the subsets of D. A discarded singleton cannot grow later.
    w = {FULL: 1}
    for x in A:
        point = sum(1 << ((x-y) % N) for y in A)
        q = w.copy()
        for m, c in w.items():
            z = m & point
            if z & (z-1):
                q[z] = q.get(z, 0) + c
        w = q
    return w

def cut(left, right, W):
    # Return the minimum cover cost and a complementary independent set.
    if not left or not right:
        return 0, left + right
    nl = len(left)
    sink = 1 + nl + len(right)
    rows, cols, caps = [], [], []
    infinity = 1 + sum(W[x] for x in left + right)
    for i, x in enumerate(left, 1):
        rows.append(0); cols.append(i); caps.append(W[x])
        for j, y in enumerate(right, nl + 1):
            if not (x & y):
                rows.append(i); cols.append(j); caps.append(infinity)
    for j, y in enumerate(right, nl + 1):
        rows.append(j); cols.append(sink); caps.append(W[y])
    graph = csr_matrix((np.array(caps, dtype=np.int64), (rows, cols)),
                       shape=(sink+1, sink+1))
    flow = maximum_flow(graph, 0, sink)
    residual = graph - flow.flow
    residual.eliminate_zeros()
    reached = set(breadth_first_order(residual, 0, directed=True,
                                      return_predecessors=False))
    keep = ([x for i, x in enumerate(left, 1) if i in reached] +
            [y for j, y in enumerate(right, nl+1) if j not in reached])
    cost = int(flow.flow_value)
    assert cost + sum(W[x] for x in keep) == infinity - 1
    return cost, keep

class Excess(Exception):
    pass

def search(A, D, stats):
    d = len(A)
    limit = 1 << d
    w = inside(A)
    hist = Counter()
    for m, c in w.items():
        hist[m.bit_count()] += c
    global_hist = {}
    for s, h in hist.items():
        global_hist[s], r = divmod(N*h, s)
        assert not r

    # At mask size s, the eligible holes meeting a fixed k-shift anchor
    # number at most k*hist[s], and also at most their cyclic global count.
    risky = {
        k for k in hist
        if sum(min(k*h, global_hist[s]) for s, h in hist.items()
               if s >= k) > limit
    }
    if not risky:
        stats["incidence_only"] += 1
        return

    W, anchors = {}, []
    for m, c in w.items():
        if m in W:
            assert W[m] == c
            continue
        orbit = {rot(m, t) for t in range(N)}
        W.update(dict.fromkeys(orbit, c))
        if m.bit_count() in risky:
            anchors.append(min(orbit))
    assert sum(W.values()) == sum(global_hist.values())

    for M in sorted(anchors, key=lambda x: (x.bit_count(), x)):
        stats["anchors"] += 1
        k = M.bit_count()
        pool = [x for x in W if x != M and x & M and x.bit_count() >= k]
        bits = [1 << i for i in range(N) if M >> i & 1]
        pairs = list(combinations(bits, 2))

        def node(P, chosen, fixed):
            clock()
            total = fixed + sum(W[x] for x in P)
            if total <= limit:
                return
            # Try first the pair with the largest possible cover saving.
            loads = {a: sum(W[x] for x in P if x & a) for a in bits}
            order = []
            for a, b in pairs:
                both = sum(W[x] for x in P if x & a and x & b)
                order.append((-(min(loads[a], loads[b])-both),
                              -(loads[a]+loads[b]-both), a, b))
            best = None
            for _, _, a, b in sorted(order):
                L, R, both, outside = [], [], [], []
                for x in P:
                    if x & a:
                        (both if x & b else L).append(x)
                    else:
                        (R if x & b else outside).append(x)
                stats["cuts"] += 1
                cost, keep = cut(L, R, W)
                if total - cost <= limit:
                    return
                if fixed + sum(W[x] for x in both + keep) > limit:
                    raise Excess(chosen + both + keep)
                score = (cost, -len(outside))
                if best is None or score > best[0]:
                    best = (score, outside)
            outside = best[1]
            assert outside
            v = max(outside, key=lambda x: (W[x], -x.bit_count(), -x))
            stats["splits"] += 1
            rest = [x for x in P if x != v]
            node([x for x in rest if x & v], chosen+[v], fixed+W[v])
            node(rest, chosen, fixed)

        try:
            node(pool, [M], W[M])
        except Excess as e:
            selected = sorted(e.args[0])
            assert len(selected) == len(set(selected))
            # Independent replay: enumerate distinct holes from translated
            # cubes, not from the multiplicity DP used in the search.
            witnesses = {}
            for t in range(N):
                cube = rot(D, t)
                h = cube
                while True:
                    witnesses[h] = witnesses.get(h, 0) | (1 << t)
                    if not h:
                        break
                    h = (h-1) & cube
            freq = Counter(witnesses.values())
            assert all(x & y for i, x in enumerate(selected)
                       for y in selected[i:])
            assert all(freq[x] == W[x] for x in selected)
            count = sum(freq[x] for x in selected)
            assert count > limit
            print("VERIFIED EXCESS", "n", N, "D", A, "B",
                  tuple(i for i in range(N) if not (D >> i & 1)),
                  "masks_with_distinct_hole_counts",
                  [(x, freq[x]) for x in selected],
                  "family_size", count, "canonical", limit, flush=True)
            raise

for d in range(2, 10):
    stats = Counter()
    classes = labeled = 0
    current = None
    try:
        for A, D, size in reps(d):
            current = A
            search(A, D, stats)
            classes += 1
            labeled += size
        assert labeled == comb(N, d)
        print("COMPLETE", "d", d, "affine_classes", classes, "labeled", labeled,
              "exact_max_for_each", 1 << d, "stats", dict(stats), flush=True)
    except TimeoutError:
        print("PARTIAL", "d", d, "completed_classes", classes,
              "completed_labeled", labeled, "last_started", current,
              "stats_including_partial_case", dict(stats), flush=True)
        break
    except Excess:
        break
```
