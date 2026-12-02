```python
import time
from collections import Counter
from functools import cache
import numpy as np

start_time = time.monotonic()

class Star:
    # Encode lambda = omega_2 - sum_i c_i alpha_i by its nonnegative c_i.
    B = 1024
    def __init__(self, n):
        self.n = n
        self.J = tuple(i for i in range(n) if i != 2)
        self.A = np.eye(n, dtype=np.int32) * 2
        for i in self.J:
            self.A[i, 2] = self.A[2, i] = -1

    def c(self, v, i):
        return (v >> (10*i)) & 1023

    def pair(self, v, i):
        return ((1 + sum(self.c(v, j) for j in self.J)) if i == 2
                else self.c(v, 2)) - 2*self.c(v, i)

    def s(self, v, i):
        d = self.pair(v, i)
        nc = self.c(v, i) + d
        assert np.all((nc >= 0) & (nc < self.B))
        return v + d*(1 << (10*i))

    def rep(self, v):
        w = []
        while v:
            i = next(i for i in range(self.n) if self.pair(v, i) < 0)
            w.append(i)
            v = self.s(v, i)
        return tuple(w)

    def act(self, w):
        v = 0
        for i in reversed(w):
            v = self.s(v, i)
        return v

    def canon(self, v):
        leaves = sorted(self.c(v, i) for i in self.J)
        return ((self.c(v, 2) << 20) +
                sum(k << (10*i) for k, i in zip(leaves, self.J)))

    def interval(self, w):
        K = np.array([0], dtype=np.int64)
        for i in reversed(w):
            d = self.pair(K, i)
            b = K[d > 0]
            K = np.union1d(K, self.s(b, i))
        return K

    def data(self, top):
        w = self.rep(top)
        L = len(w)
        K = self.interval(w)
        N = len(K)
        G = np.empty((N, self.n), dtype=np.int32)
        f = np.zeros(N, dtype=np.int32)
        for i in reversed(range(self.n)):
            t = self.s(K, i)
            col = np.searchsorted(K, t).clip(max=N-1)
            G[:, i] = np.where(K[col] == t, col, -1)
            f[t < K] = i
        parent = G[np.arange(N), f]
        parent[0] = 0
        assert np.all(parent[1:] < np.arange(1, N)) and min(parent) >= 0
        h = (K != 0).astype(np.int32)
        t = parent.copy()
        while t.any():
            h += h[t]
            t = t[t]
        levels = [np.flatnonzero(h == j) for j in range(L+1)]
        assert len(levels[-1]) == 1 and K[levels[-1][0]] == top
        D = np.full((N, L), -1, dtype=np.int32)
        M = np.zeros((N, L), dtype=np.uint8)
        R = np.empty((N, self.n), dtype=np.int64)
        R[0] = [1 << i for i in range(self.n)]
        for k, v in enumerate(levels[1:], 1):
            p, i = parent[v], f[v]
            R[v] = R[p] - R[p, i, None] * self.A[i]
            D[v, 0] = p
            if k > 1:
                a = D[p, :k-1]
                j = i[:, None]
                b = G[a, j]
                assert b.min() >= 0
                D[v, 1:k] = b
                # If s_j fixes the coset a, a_min^{-1} alpha_j is
                # a simple parabolic root. Its bit is (a_min rho)_j
                # for the regular weight with rho_i = 2^i.
                mask = np.where(a == b, R[a, j], 0)
                assert np.all((mask >= 0) & ((mask & (mask-1)) == 0) &
                              (mask < (1 << self.n)))
                M[v, 1:k] = M[p, :k-1] ^ mask.astype(np.uint8)
        q = h - L + np.bincount(D[D >= 0], minlength=N)
        assert q.min() == 0 and not q[levels[-1][0]]
        live = q > 0
        for k in range(L, 0, -1):
            v = levels[k]
            live[D[v[live[v]], :k]] = True
        eligible = live & (q == 0)
        r, j = np.nonzero((q[:, None] > 0) & (D >= 0) & (M == 0))
        a = D[r, j]
        det = np.bincount(a, minlength=N)
        cover = np.bincount(a[h[r] == h[a]+1], minlength=N)
        return K, h, D, M, q, eligible, det, cover

def txt(w):
    return ''.join(map(str, w)) or 'e'

old, new = Star(5), Star(6)

@cache
def lifts(v, leaf):
    # All lifts over all reduced expressions of the old minimal word,
    # including the two unsplit extremes, which are filtered at the top.
    if not v:
        return frozenset([0])
    out = set()
    for i in range(old.n):
        if old.pair(v, i) < 0:
            for a in lifts(old.s(v, i), leaf):
                for j in ((i, 5) if i == leaf else (i,)):
                    assert new.pair(a, j) > 0
                    out.add(new.s(a, j))
    return frozenset(out)

def analyze_seed_level(depth, front):
    jobs = set()
    seeds = 0
    for p in sorted(front):
        K, h, D, M, q, eligible, det, cover = old.data(p)
        if not np.any(eligible & (det == 1)):
            continue
        seeds += 1
        for leaf in old.J:
            for v in lifts(p, leaf):
                if new.c(v, leaf) and new.c(v, 5):
                    jobs.add(new.canon(v))
    return seeds, sorted(jobs)

def cert(top, data, ix):
    K, h, D, M, q, elig, det, cover = data
    u = new.rep(top)
    L = len(u) + len(new.J)
    x = int(K[ix])
    near = [(int(r), int(j)) for r, j in zip(*np.nonzero((D == ix) & (M == 0)))]
    for iz in np.argsort(h):
        if q[iz] <= 0:
            continue
        b = x
        for i in new.rep(int(K[iz])):
            if new.pair(b, i) < 0:
                b = new.s(b, i)
        if not b:
            break
    else:
        raise AssertionError("no witness")
    return (txt(u), txt(new.rep(x)), txt(new.rep(int(K[iz]))),
            L, int(L+q[ix]), int(L+q[iz]),
            [(txt(new.rep(int(K[r]))), int(h[r]+5), int(L+q[r])) for r, j in near])

# Cross-check the independently implemented degree and maximal-edge counts.
u0 = new.act(tuple(map(int, '2102452102432102')))
K, h, D, M, q, elig, det, cover = new.data(u0)
assert len(K) == 786 and Counter(map(int, 21+q)) == {
    21:330, 22:204, 23:48, 24:84, 26:48, 28:36, 30:18, 42:12, 44:6}
assert not elig.any()
for k in range(1, 17):
    assert np.all(np.diff(np.sort(D[h == k, :k], axis=1), axis=1) > 0)
print('Independent check: explicit split top OK', flush=True)

def experiment():
    front = {0}
    total = Counter()
    histogram = Counter()
    for depth in range(1, 23):
        front = {old.canon(old.s(p, i)) for p in front for i in range(old.n)
                 if old.pair(p, i) > 0}
        seeds, jobs = analyze_seed_level(depth, front)
        s, H = Counter(), Counter()
        for v in jobs:
            data = new.data(v)
            K, h, D, M, q, eligible, det, cover = data
            s['top_orbits'] += 1
            s['starts'] += len(K)
            s['zero'] += int(np.count_nonzero(q == 0))
            s['eligible'] += int(eligible.sum())
            H.update(zip(map(int, cover[eligible]), map(int, (det-cover)[eligible])))
            for a in np.flatnonzero(eligible & (cover == 0)):
                print('NO DETECTING COVER; words before 01345: top,x,witness; '
                      'L,dx,dz; all maximal neighbors (word,length,degree)',
                      cert(v, data, a), flush=True)
                if det[a] == 0:
                    return
            if time.monotonic() - start_time > 258:
                print('PARTIAL LEVEL', depth, 'of', len(jobs),
                      'last top', txt(new.rep(v)), dict(s), dict(H))
                print('COMPLETED EARLIER LEVELS', dict(total), dict(histogram), flush=True)
                return
        total.update(s)
        histogram.update(H)
        print('depth', depth, 'old sole-detector seed orbits', seeds,
              dict(s), 'eligible (detecting covers,noncovers)', dict(sorted(H.items())),
              'sec', round(time.monotonic()-start_time, 1), flush=True)
    print('ALL LEVELS', dict(total), dict(sorted(histogram.items())), flush=True)

experiment()
```
