```python
from collections import defaultdict, deque
from itertools import combinations, islice
from time import monotonic

import numpy as np
from pysat.card import ITotalizer
from pysat.solvers import Solver

seed = [int(s, 16) for s in """
550007e 27fc 5500078 27f0 27e0 5500040 5500000 ef00 ee00 fc00
3e800 ff000 2afe000 2c000 20f8000 f0000 2ae0000 2ac0000 2a80000
2a00000 7e00000 7c00000 7800000 7000000 6000000 4000000 0
""".split()]
old = list(combinations(range(27), 2))
m = len(old)
n = 28
q = np.array(list(combinations(range(n), 4)), dtype=np.int16)
u, v, w = np.ogrid[:n, :n, :n]
inside = (np.minimum(u, v) < w) & (w < np.maximum(u, v))
cap = 10
clock = monotonic()
deadline = clock + 250
counter = ITotalizer(lits=list(range(1, m + 1)), ubound=cap, top_id=m + 27)

def verify(red):
    counts = [0, 0]
    total = 0
    it = combinations(range(n), 9)
    while batch := list(islice(it, 40000)):
        t = np.array(batch, dtype=np.int16)
        total += len(t)
        for h, order in enumerate(([0,8,1,7,2,6,3,5,4], [8,0,7,1,6,2,5,3,4])):
            p = t[:, order]
            counts[h] += int(red[p[:, :-1], p[:, 1:]].all(axis=1).sum())
    blue_count = int((~red[q, np.roll(q, -1, axis=1)]).all(axis=1).sum())
    print("independent counts:", total, counts, len(q), blue_count, flush=True)
    assert (total, counts, len(q), blue_count) == (6906900, [0, 0], 20475, 0)
    print("red rows:", " ".join(
        format(sum(1 << j for j in range(i + 1, n) if red[i, j]), "x")
        for i in range(n)), flush=True)

class Gap:
    def __init__(self, x):
        self.x = x
        self.base = np.zeros((n, n), dtype=bool)
        self.lit = np.zeros((n, n), dtype=np.int16)
        self.ends = [None]
        for e, (a, b) in enumerate(old, 1):
            i, j = a + (a >= x), b + (b >= x)
            self.ends.append((i, j))
            r = bool(seed[a] & (1 << b))
            self.base[i, j] = self.base[j, i] = r
            self.lit[i, j] = self.lit[j, i] = -e if r else e
        for a in range(27):
            i = a + (a >= x)
            self.lit[i, x] = self.lit[x, i] = m + 1 + a
        self.master = Solver(name="g4", bootstrap_with=counter.cnf.clauses)
        self.used = set()
        self.learned = set()
        self.calls = 0

    def learn(self, rows):
        before = len(self.learned)
        for row in rows:
            c = tuple(sorted(map(int, row)))
            if c not in self.learned:
                self.learned.add(c)
                self.master.add_clause(c)
                self.used.update(abs(z) for z in c if abs(z) <= m)
        return len(self.learned) - before

    def oracle(self, flips):
        self.calls += 1
        x = self.x
        red = self.base.copy()
        for e in flips:
            i, j = self.ends[e]
            red[i, j] = red[j, i] = not red[i, j]

        # With x-edges blue, enumerate every potentially forbidden perimeter.
        qnext = np.roll(q, -1, axis=1)
        bclauses = self.lit[q, qnext][(~red[q, qnext]).all(axis=1)]

        # With x-edges red, enumerate every potentially forbidden inward traversal.
        red[x, :] = red[:, x] = True
        red[x, x] = False
        ext = inside & red[None, :, :]
        p = np.argwhere(red).astype(np.int16)
        for _ in range(7):
            h, k = np.nonzero(ext[p[:, -2], p[:, -1]])
            p = np.column_stack((p[h], k.astype(np.int16)))
        rclauses = -self.lit[p[:, :-1], p[:, 1:]]

        groups = {}
        old_conflicts = []
        for sign, rows in ((1, bclauses), (-1, rclauses)):
            if not len(rows):
                continue
            ids = np.abs(rows)
            inc = ids > m
            only = ~inc.any(axis=1)
            if only.any():
                old_conflicts.append(rows[only])
            keep = ~only
            if not keep.any():
                continue
            ids, inc, rows = ids[keep], inc[keep], rows[keep]
            lo = np.where(inc, ids, 999).min(axis=1).astype(np.int32)
            hi = np.where(inc, ids, 0).max(axis=1)
            keys = lo * 512 + hi
            perm = np.argsort(keys)
            vals, starts = np.unique(keys[perm], return_index=True)
            for key, block in zip(vals.tolist(), np.split(perm, starts[1:])):
                a, b = divmod(key, 512)
                groups[sign * a, sign * b] = rows[block]

        if old_conflicts:
            assert sum(self.learn(rows) for rows in old_conflicts) > 0
            return False

        adj = defaultdict(list)
        for key in groups:
            a, b = key
            adj[-a].append((b, key))
            if a != b:
                adj[-b].append((a, key))

        def path(s, t):
            parent = {s: None}
            queue = deque([s])
            while queue:
                h = queue.popleft()
                for k, reason in adj[h]:
                    if k in parent:
                        continue
                    parent[k] = (h, reason)
                    if k == t:
                        out = []
                        while k != s:
                            k, reason = parent[k]
                            out.append(reason)
                        return out
                    queue.append(k)
            return None

        core = set()
        for a in range(m + 1, m + 28):
            f = path(a, -a)
            if f:
                g = path(-a, a)
                if g:
                    core.update(f)
                    core.update(g)
        if core:
            # Every row for a core clause can serve as its supporting copy.
            assert sum(self.learn(groups[key]) for key in core) > 0
            return False

        with Solver(name="g4", bootstrap_with=list(groups)) as s:
            assert s.solve()
            model = set(s.get_model() or [])
        for a in range(27):
            j = a + (a >= x)
            red[x, j] = red[j, x] = m + 1 + a in model
        print("candidate gap:", x, "old flips:", [old[e-1] for e in sorted(flips)], flush=True)
        verify(red)
        return True

def run():
    gaps = [Gap(x) for x in range(n)]
    for gap in gaps:
        if gap.oracle(set()):
            return
    print("exhausted radius 0 across all 28 gaps", flush=True)

    for budget in range(1, cap + 1):
        for gap in gaps:
            while monotonic() < deadline:
                gap.master.conf_budget(3000)
                status = gap.master.solve_limited(assumptions=[-counter.rhs[budget]])
                if status is None:
                    continue
                if not status:
                    break
                flips = gap.used.intersection(gap.master.get_model())
                assert len(flips) <= budget
                if gap.oracle(flips):
                    return
            else:
                print("last common exhausted radius:", budget - 1, flush=True)
                return
        print("exhausted radius", budget, "across all 28 gaps;",
              "oracle calls", sum(g.calls for g in gaps),
              "elapsed", round(monotonic() - clock, 1), flush=True)

run()
```
