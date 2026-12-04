```python
from functools import cache
from itertools import combinations_with_replacement
from math import factorial, prod
from collections import Counter
import time
import numpy as np

@cache
def compositions(n, k):
    if k == 1:
        return ((n,),)
    return tuple((j,) + x for j in range(n + 1)
                 for x in compositions(n - j, k - 1))

class BallotBatch:
    def __init__(self, a, mu, D):
        self.D = D
        k = len(mu)

        # Q[i,j] is the cumulative count of letter j after the first i rows.
        # Reading a weakly increasing row backwards is ballot precisely when
        # Q[i+1,j+1] <= Q[i,j]. Enumerate these interlacing chains backwards.
        @cache
        def chains(i, q):
            if i == 0:
                return np.zeros((1, k, 1), dtype=np.int16) if not any(q) else None
            caps = tuple(q[j] - v for j, v in enumerate(q[1:] + (0,)))
            blocks = []
            for x in compositions(D * a[i-1], k):
                if any(v > c for v, c in zip(x, caps)):
                    continue
                p = tuple(v - w for v, w in zip(q, x))
                z = chains(i-1, p)
                if z is not None:
                    blocks.append(z)
            if not blocks:
                return None
            n = sum(z.shape[-1] for z in blocks)
            out = np.empty((i+1, k, n), dtype=np.int16)
            np.concatenate(blocks, axis=-1, out=out[:-1])
            out[-1] = np.array(q, dtype=np.int16)[:, None]
            return out

        root = chains(len(a), tuple(D * x for x in mu))
        chains.cache_clear()
        assert root is not None
        self.Q = list(root)
        self.n = root.shape[-1]
        self.F = [self.threshold(i) for i in range(len(a)-1)]

    def threshold(self, i):
        x = self.Q[i+1] - self.Q[i]
        y = self.Q[i+2] - self.Q[i+1]
        delta = y[0].copy()
        best = delta.copy()
        for j in range(1, len(y)):
            delta += y[j] - x[j-1]
            np.maximum(best, delta, out=best)
        return (best + self.D - 1) // self.D

    def swap(self, i):
        # Reflect each intermediate cumulative count in its allowed interval.
        # This bijectively swaps two adjacent row lengths, even with repetitions.
        q, m, r = self.Q[i:i+3]
        upper, lower = r.copy(), q.copy()
        upper[1:] = np.minimum(r[1:], q[:-1])
        lower[:-1] = np.maximum(q[:-1], r[1:])
        self.Q[i+1] = upper + lower - m
        js = range(max(0, i-1), min(len(self.F), i+2))
        old = [(j, self.F[j]) for j in js]
        for j in js:
            self.F[j] = self.threshold(j)
        return m, old

    def restore(self, i, saved):
        self.Q[i+1], old = saved
        for j, v in old:
            self.F[j] = v

    def counts(self, lo, widths):
        idx = np.zeros(self.n, dtype=np.intp)
        for f, l, w in zip(self.F, lo, widths):
            idx *= w
            idx += f - l
        h = np.bincount(idx, minlength=prod(widths)).reshape(widths)
        for j in range(len(widths)):
            h = h.cumsum(axis=j)
        return h

    def indices(self, g):
        ok = np.ones(self.n, dtype=bool)
        for f, v in zip(self.F, g):
            ok &= f <= v
        return np.flatnonzero(ok)

    def array(self, j):
        return np.diff(np.stack([q[:, j] for q in self.Q]), axis=0)

def partitions(a, g):
    lam = tuple(sum(g[i:]) for i in range(7))
    return lam, tuple(x+y for x, y in zip(lam, a))

def certificate(a, mu, g, batches):
    base, doubled = batches
    ids = base.indices(g)
    B = [base.array(j) for j in ids]
    assert len(B) == 3
    sums = {(x+y).tobytes() for x, y in combinations_with_replacement(B, 2)}
    ys = doubled.indices(g)
    j = next(j for j in ys if doubled.array(j).tobytes() not in sums)
    if len(sums) == 6:
        g = tuple(max(0, a[i+1]-a[i], int(base.F[i][ids].max()),
                      int(doubled.F[i][j])) for i in range(6))
    lam, nu = partitions(a, g)
    print("COUNTEREXAMPLE", dict(a=a, g=g, lam=lam, mu=mu, nu=nu,
          H1=len(base.indices(g)), H2=len(doubled.indices(g)),
          distinct_pair_sums=len(sums), B=[x.tolist() for x in B],
          Y=doubled.array(j).tolist()), flush=True)

def experiment(t, u, v, merged):
    a0 = tuple(sorted((t, t, 1, 1, 1, u, v)))
    mu = (t+2, t+1, 2) if merged else (t+2, t+1, u, v)
    batches = [BallotBatch(a0, mu, D) for D in (1, 2)]
    stats = Counter()

    def visit(a):
        lo = tuple(max(0, y-x) for x, y in zip(a, a[1:]))
        # Above g_i=a_{i+1} this interface imposes no restriction at ANY scale.
        widths = tuple(y-l+1 for y, l in zip(a[1:], lo))
        h, h2 = (z.counts(lo, widths) for z in batches)
        three = h == 3
        bad = three & (h2 != 5) & (h2 != 6)
        if bad.any():
            pos = np.argwhere(bad)[0]
            g = tuple(l+int(p) for l, p in zip(lo, pos))
            certificate(a, mu, g, batches)
            raise SystemExit
        stats["orders"] += 1
        stats["gap_vectors"] += h.size
        stats["H1=3,H2=5"] += int(np.count_nonzero(three & (h2 == 5)))
        stats["H1=3,H2=6"] += int(np.count_nonzero(three & (h2 == 6)))
        stats["H1=3,all_interfaces_overlap"] += int(three[(slice(None, -1),)*6].sum())

        # Unique parent: undo the leftmost inversion. Thus every distinct
        # permutation is visited once, without assuming gap counts are symmetric.
        for i in range(6):
            if a[i] >= a[i+1]:
                continue
            b = a[:i] + (a[i+1], a[i]) + a[i+2:]
            if any(b[j] > b[j+1] for j in range(i)):
                continue
            saved = [z.swap(i) for z in batches]
            visit(b)
            for z, s in zip(batches, saved):
                z.restore(i, s)

    visit(a0)
    assert stats["orders"] == factorial(7)//prod(factorial(n) for n in Counter(a0).values())
    return tuple(z.n for z in batches), stats

cases = [(t, u, v, merged) for t in (2, 3, 4)
         for u in range(1, t+2) for v in range(1, u+1)
         for merged in ((False, True) if u == v == 1 else (False,))]
start = time.monotonic()
totals = Counter()
for i, case in enumerate(cases):
    n, s = experiment(*case)
    totals.update(s)
    print(i, case, "unrestricted ballot counts", n, dict(s), flush=True)
    if time.monotonic() - start > 220:
        break
print("completed", i+1, "of", len(cases), "totals", dict(totals), flush=True)
```
