```python
from collections import defaultdict, deque
from itertools import combinations, islice
from time import monotonic

import numpy as np
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
from pysat.solvers import Solver

seed = [int(s, 16) for s in """
550007e 27fc 5500078 27f0 27e0 5500040 5500000 ef00 ee00 fc00
3e800 ff000 2afe000 2c000 20f8000 f0000 2ae0000 2ac0000 2a80000
2a00000 7e00000 7c00000 7800000 7000000 6000000 4000000 0
""".split()]
old = list(combinations(range(27), 2))
m = len(old)
q = np.array(list(combinations(range(28), 4)), dtype=np.int16)
qn = np.roll(q, -1, axis=1)
i, j, k = np.ogrid[:28, :28, :28]
inside = (np.minimum(i, j) < k) & (k < np.maximum(i, j))
endpoint_mask = [0] + [(1 << a) | (1 << b) for a, b in old] + [1 << a for a in range(27)]
pending = [[] for _ in range(28)]
covered = {}
data = []

for x in range(28):
    lift = [a + (a >= x) for a in range(27)]
    red = np.zeros((28, 28), dtype=bool)
    lit = np.zeros((28, 28), dtype=np.int16)
    ends = [None]
    for e, (a, b) in enumerate(old, 1):
        u, v = lift[a], lift[b]
        ends.append((u, v))
        r = bool(seed[a] & (1 << b))
        red[u, v] = red[v, u] = r
        lit[u, v] = lit[v, u] = -e if r else e
    for a, u in enumerate(lift):
        lit[x, u] = lit[u, x] = m + 1 + a
    data.append((red, lit, ends, lift))

def learn(x, rows):
    for row in rows:
        c = tuple(sorted(map(int, row)))
        if any(abs(z) > m for z in c):
            vertices = 0
            for z in c:
                vertices |= endpoint_mask[abs(z)]
            # Moving x within these gaps preserves the order on this copy.
            lo = (vertices & ((1 << x) - 1)).bit_length()
            above = vertices >> x
            hi = x + (above & -above).bit_length() - 1 if above else 27
        else:
            lo, hi = 0, 27
        mask = (1 << (hi + 1)) - (1 << lo)
        was = covered.get(c, 0)
        new = mask & ~was
        if new:
            covered[c] = was | mask
            while new:
                bit = new & -new
                pending[bit.bit_length() - 1].append(c)
                new ^= bit

def verify(red, x, flips):
    counts = [0, 0]
    total = 0
    it = combinations(range(28), 9)
    while batch := list(islice(it, 40000)):
        t = np.array(batch, dtype=np.int16)
        total += len(t)
        for h, order in enumerate(([0,8,1,7,2,6,3,5,4], [8,0,7,1,6,2,5,3,4])):
            p = t[:, order]
            counts[h] += int(red[p[:, :-1], p[:, 1:]].all(axis=1).sum())
    blue = int((~red[q, qn]).all(axis=1).sum())
    assert (total, counts, len(q), blue) == (6906900, [0, 0], 20475, 0)
    print("gap", x, "old edits", [old[e - 1] for e in flips])
    print("red rows:", " ".join(format(sum(1 << v for v in range(u + 1, 28)
                                          if red[u, v]), "x") for u in range(28)))
    print("nine-subsets", total, "red counts", counts,
          "quadruples", len(q), "blue count", blue, flush=True)

def oracle(x, flips):
    base, lit, ends, lift = data[x]
    red = base.copy()
    for e in flips:
        u, v = ends[e]
        red[u, v] = red[v, u] = not red[u, v]
    blue_rows = lit[q, qn][(~red[q, qn]).all(axis=1)]
    red[x, :] = red[:, x] = True
    red[x, x] = False
    ext = inside & red[None, :, :]
    p = np.argwhere(red).astype(np.int16)
    for _ in range(7):
        h, v = np.nonzero(ext[p[:, -2], p[:, -1]])
        p = np.column_stack((p[h], v.astype(np.int16)))
    red_rows = -lit[p[:, :-1], p[:, 1:]]
    old_conflict = False
    for rows in (blue_rows, red_rows):
        only = (np.abs(rows) <= m).all(axis=1)
        if only.any():
            learn(x, rows[only])
            old_conflict = True
    if old_conflict:
        return False

    groups = {}
    adj = defaultdict(list)
    for sign, rows in ((1, blue_rows), (-1, red_rows)):
        if not len(rows):
            continue
        ids = np.abs(rows).astype(np.int32)
        lo = np.where(ids > m, ids, 999).min(axis=1)
        hi = np.where(ids > m, ids, 0).max(axis=1)
        keys = lo * 512 + hi
        perm = np.argsort(keys)
        vals, starts = np.unique(keys[perm], return_index=True)
        for val, block in zip(vals.tolist(), np.split(perm, starts[1:])):
            u, v = divmod(val, 512)
            key = a, b = sign * u, sign * v
            groups[key] = rows[block]
            adj[-a].append((b, key))
            if a != b:
                adj[-b].append((a, key))

    def path(s, t):
        parent = {s: None}
        todo = deque([s])
        while todo:
            u = todo.popleft()
            for v, reason in adj[u]:
                if v in parent:
                    continue
                parent[v] = (u, reason)
                if v == t:
                    out = []
                    while v != s:
                        v, reason = parent[v]
                        out.append(reason)
                    return out
                todo.append(v)
        return []

    core = set()
    for a in range(m + 1, m + 28):
        f = path(a, -a)
        if f and (g := path(-a, a)):
            core.update(f)
            core.update(g)
    if core:
        for key in core:
            learn(x, groups[key])
        return False

    with Solver(name="g4", bootstrap_with=list(groups)) as s:
        assert s.solve()
        model = set(s.get_model() or [])
    for a, u in enumerate(lift):
        red[x, u] = red[u, x] = m + a + 1 in model
    verify(red, x, flips)
    return True

def run():
    deadline = monotonic() + 250
    for x in range(28):
        if oracle(x, []):
            return
    print("exhausted radius 0 across all 28 gaps", flush=True)

    masters = []
    for x in range(28):
        f = WCNF()
        for e in range(1, m + 1):
            f.append([-e], weight=1)
        masters.append(RC2(f, solver="g4"))
    lower = [1] * 28
    for budget in range(1, m + 1):
        for x, master in enumerate(masters):
            while lower[x] <= budget:
                if monotonic() >= deadline:
                    return
                for c in pending[x]:
                    master.add_clause(c)
                pending[x].clear()
                # Exact minimum edit cost for the supporting copies learned so far.
                model = master.compute()
                if model is None:
                    lower[x] = m + 1
                    break
                flips = [e for e in model if 0 < e <= m]
                assert len(flips) == master.cost and len(flips) >= lower[x]
                lower[x] = len(flips)
                if lower[x] > budget:
                    break
                if oracle(x, flips):
                    return
                assert pending[x]
        print("exhausted radius", budget, "across all 28 gaps", flush=True)

run()
```
