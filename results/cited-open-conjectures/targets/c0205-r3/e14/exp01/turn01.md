```python
import itertools
import random
from collections import Counter

import numpy as np
from scipy.optimize import linear_sum_assignment

n, k = 18, 4
F = (1 << n) - 1
V = range(n)
pc = np.fromiter((i.bit_count() for i in range(F + 1)), dtype=np.int8)
valid = (pc >= 1) & (pc <= n - k)
tiny = [np.array([s for s in range(512) if (s & m) == s], dtype=np.int32)
        for m in range(512)]

def unions(rows):
    a = np.zeros(F + 1, dtype=np.int32)
    for i, r in enumerate(rows):
        b = 1 << i
        a[b:2*b] = a[:b] | r
    return a

def columns(rows):
    return [sum(1 << i for i in V if rows[i] & (1 << j)) for j in V]

def minimize(host, initial_slack, seed):
    rows = host.copy()
    cols = columns(rows)
    slack = initial_slack.copy()
    order = [(i, j) for i in V for j in V if rows[i] & (1 << j)]
    random.Random(seed).shuffle(order)
    witnesses = {}
    for i, j in order:
        # Exactly these row sets lose column j if edge (i,j) is deleted.
        free = F ^ cols[j]
        ts = ((1 << i) | tiny[free & 511][:, None]
              | (tiny[free >> 9] << 9)).ravel()
        ts = ts[valid[ts]]
        tight = ts[slack[ts] == 0]
        if tight.size:
            witnesses[i, j] = int(tight[0])
        else:
            rows[i] ^= 1 << j
            cols[j] ^= 1 << i
            slack[ts] -= 1

    nb = unions(rows)
    exact = pc[nb] - pc - k
    assert np.array_equal(exact[valid], slack[valid]) and exact[valid].min() == 0
    assert len(witnesses) == sum(r.bit_count() for r in rows)
    for (i, j), t in witnesses.items():
        assert exact[t] == 0 and (t & cols[j]) == 1 << i and rows[i] & (1 << j)
    return rows, witnesses, nb

def diagonal(rows):
    cols = columns(rows)
    c = np.array([[int(rows[i].bit_count() == 5 and cols[j].bit_count() == 5)
                   if rows[i] & (1 << j) else 99 for j in V] for i in V])
    ix, m = linear_sum_assignment(c)
    assert list(ix) == list(V) and max(c[ix, m]) <= 1
    cost = int(sum(c[ix, m]))

    # Integer assignment dual: feasible potentials with the same objective
    # certify the exact optimum, independently of the optimizer's status.
    delta = c[:, m] - c[ix, m]
    u = np.zeros(n, dtype=int)
    for _ in range(n - 1):
        u = np.minimum(u, (delta + u).min(axis=1))
    v = np.empty(n, dtype=int)
    v[m] = c[ix, m] - u
    assert np.all(u[:, None] + v <= c) and int(u.sum() + v.sum()) == cost

    free_rows = [sum(1 << j for j in V if c[i, j] == 0) for i in V]
    nb0 = unions(free_rows)
    deficiency = pc - pc[nb0]
    t = int(deficiency.argmax())
    assert (int(deficiency[t]) > 0) == (cost > 0)
    return cost, m.tolist(), u.tolist(), v.tolist(), (t, int(nb0[t]))

def export_zero(rows, m, witnesses, nb):
    def contract(cm):
        return sum(1 << v for v, j in enumerate(m) if cm & (1 << j))

    out = [contract(r) ^ (1 << i) for i, r in enumerate(rows)]
    inc = columns(out)
    degrees = [(inc[i].bit_count(), out[i].bit_count()) for i in V]
    assert all(min(p) >= k and p != (k, k) for p in degrees)
    print("ZERO: vertices are rows 0..17; out-neighbor masks", out)
    print("degrees (in,out)", degrees)

    def reaches_all(adj, live):
        seen = todo = live & -live
        while todo:
            b = todo & -todo
            todo ^= b
            new = adj[b.bit_length() - 1] & live & ~seen
            todo |= new
            seen |= new
        return seen == live

    checks = []
    for s in range(k):
        for S in itertools.combinations(V, s):
            live = F ^ sum(1 << v for v in S)
            checks.append(int(reaches_all(out, live) and reaches_all(inc, live)))
    assert len(checks) == 988 and all(checks)
    print("deletion checks: sizes 0..3, lexicographic within size, first check = bit 0:",
          hex(sum(b << i for i, b in enumerate(checks))))

    cuts = []
    for (i, j), t in sorted(witnesses.items()):
        h = m.index(j)
        if i == h:
            continue
        exits = contract(int(nb[t])) & ~t
        assert t & (1 << i) and exits & (1 << h) and exits.bit_count() == k
        s = exits ^ (1 << h)
        w = F ^ (t | s)
        crossing = [(a, out[a] & w) for a in V if t & (1 << a) and out[a] & w]
        assert s.bit_count() == 3 and crossing == [(i, 1 << h)]
        cuts.append((i, h, t, s))
    assert len(cuts) == sum(x.bit_count() for x in out)
    print("per-arc (tail,head,U-mask,S-mask); W=complement(U union S):", cuts)

host = [sum(1 << j for j in V
            if not (i < 6 and j < 8) and not (4 <= i < 10 and 4 <= j < 12))
        for i in V]
initial = pc[unions(host)] - pc - k
assert initial[valid].min() == 0
assert all(initial[t] == 0 for t in (0x3f, 0x3f0, 0x30, 0x3ff))
control = [sum(1 << ((i + d) % n) for d in range(8, 13)) for i in V]
assert all((r & h) == r for r, h in zip(control, host))
assert (pc[unions(control)] - pc - k)[valid].min() == 0
assert diagonal(control)[0] == 18

print("Host edges", sum(r.bit_count() for r in host),
      "admissible row sets checked per result", int(valid.sum()), "control optimum 18")
print("seed edges degree5_rows degree5_cols optimum Hall_row_mask Hall_neighbor_mask")
hist, distinct, best = Counter(), set(), None
for seed in range(16):
    rows, wit, nb = minimize(host, initial, seed)
    cost, m, u, v, hall = diagonal(rows)
    cols = columns(rows)
    print(seed, len(wit), sum(r.bit_count() == 5 for r in rows),
          sum(c.bit_count() == 5 for c in cols), cost, *map(hex, hall), flush=True)
    hist[cost] += 1
    distinct.add(tuple(rows))
    if best is None or cost < best[0]:
        best = (cost, seed, rows, m, u, v, hall)
    if cost == 0:
        export_zero(rows, m, wit, nb)

cost, seed, rows, m, u, v, hall = best
print("distinct labeled results", len(distinct), "optimum histogram", sorted(hist.items()))
print("best seed", seed, "cost", cost, "row masks (bit 0 = column 0)", list(map(hex, rows)))
print("best matching (column per row, 0-based)", m)
print("best integer dual row/column potentials", u, v)
print("best Hall witness after removing all 5/5 edges, T and N(T)", *map(hex, hall))
```
