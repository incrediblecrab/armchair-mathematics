```python
from collections import Counter
from itertools import combinations
from time import monotonic
import numpy as np
from scipy.optimize import linear_sum_assignment

class Search:
    def __init__(self, n):
        self.n = n
        self.I = np.arange(n)
        self.bits = 1 << self.I
        self.pop = np.array([s.bit_count() for s in range(1 << n)], dtype=np.int16)
        self.req = np.where((self.pop >= 1) & (self.pop <= n-3), self.pop+3, 0)
        self.interior = (self.pop >= 2) & (self.pop <= n-4)
        self.unions = np.zeros(1 << n, dtype=np.int32)

    def scan(self, B):
        n, U = self.n, self.unions
        rows = B @ self.bits
        for i, row in enumerate(rows):
            b = 1 << i
            U[b:2*b] = U[:b] | row
        counts = self.pop[U]
        if np.any(counts < self.req):
            return None
        rd, cd = B.sum(1), B.sum(0)
        # Singleton tight sets certify degree-4 rows. Sets of size n-3
        # can certify only degree-4 columns, and certify all their edges.
        d = B & (rd[:, None] > 4) & (cd > 4)
        tight = np.flatnonzero(self.interior & (counts == self.req))
        if tight.size:
            for i in np.flatnonzero(d.any(1)):
                b = 1 << int(i)
                t = tight[(tight & b) != 0]
                if t.size:
                    # j survives iff every tight set containing i still
                    # reaches column j from a row other than i.
                    common = np.bitwise_and.reduce(U[t ^ b])
                    d[i] &= (common & self.bits) != 0
        return rd, cd, d

    def assess(self, B):
        result = self.scan(B)
        if result is None:
            return None
        rd, cd, d = result
        # In a matching avoiding low-low, each low endpoint uses a
        # different pair, so the number p of high-high pairs is fixed.
        p = self.n - int((rd == 4).sum() + (cd == 4).sum())
        if p < 1:
            return None
        allowed = B & ((rd[:, None] > 4) | (cd > 4))
        cost = np.where(allowed, np.where(d, 0, 1), 2*self.n+1)
        _, m = linear_sum_assignment(cost)
        if not allowed[self.I, m].all():
            return None
        assert int(((rd > 4) & (cd[m] > 4)).sum()) == p
        gap = int(d.sum() - d[self.I, m].sum())
        return gap, m, d, rd, cd, p

    def start(self, rng):
        B = np.zeros((self.n, self.n), dtype=bool)
        for _ in range(6):
            costs = rng.random(B.shape)
            costs[B] = np.inf
            _, perm = linear_sum_assignment(costs)
            B[self.I, perm] = True
        return B

def direct(B, m):
    n = len(m)
    D = B[:, m].copy()
    assert D.diagonal().all()
    np.fill_diagonal(D, False)
    out = list(map(int, D @ (1 << np.arange(n))))
    subsets = [(s, sum(1 << i for i in t)) for s in range(3)
               for t in combinations(range(n), s)]
    full = (1 << n)-1

    def reach(u, deleted):
        seen = frontier = 1 << u
        while frontier:
            bit = frontier & -frontier
            frontier ^= bit
            new = out[bit.bit_length()-1] & ~(deleted | seen)
            seen |= new
            frontier |= new
        return seen

    strong = [0, 0, 0]
    for size, S in subsets:
        live = full ^ S
        strong[size] += all(reach(u, S) == live for u in range(n) if live >> u & 1)
    witnesses, redundant = [], []
    for u, v in zip(*D.nonzero()):
        u, v = int(u), int(v)
        bit = 1 << v
        out[u] ^= bit
        for _, S in subsets:
            if not (S & ((1 << u) | bit)) and not (reach(u, S) & bit):
                witnesses.append((u, v, S))
                break
        else:
            redundant.append((u, v))
        out[u] ^= bit
    degrees = list(zip(map(int, D.sum(1)), map(int, D.sum(0))))
    return strong, witnesses, redundant, degrees

def run(n, attempts=5000, seconds=108):
    search = Search(n)
    I = search.I
    control = np.zeros((n, n), dtype=bool)
    for shift in range(4):
        control[I, (I+shift) % n] = True
    cstrong, cw, cr, cdeg = direct(control, I)
    expected = [1, n, n*(n-1)//2]
    assert cstrong == expected and not cr and len(cw) == 3*n
    assert set(cdeg) == {(3, 3)} and not search.scan(control)[2].any()
    assert search.assess(control) is None
    print("control", n, "strong deletion counts", cstrong, "critical arcs", len(cw),
          "degree-(3,3) vertices", n, flush=True)

    seed = 261014979 + n
    rng = np.random.default_rng(seed)
    hist = Counter()
    best = None
    feasible = states = tried = 0
    start = monotonic()
    for trial in range(attempts):
        if monotonic()-start >= seconds:
            break
        tried += 1
        B = search.start(rng)
        st = search.assess(B)
        if st is None:
            continue
        feasible += 1
        order = rng.permutation(np.flatnonzero(B)).tolist()
        for edge in [None] + order:
            if edge is not None:
                i, j = divmod(edge, n)
                _, _, d, rd, cd, p = st
                if not d[i, j] or p <= int(rd[i] == 5) + int(cd[j] == 5):
                    continue
                B[i, j] = False
                nxt = search.assess(B)
                if nxt is None:
                    B[i, j] = True
                    continue
                st = nxt
            states += 1
            gap, m, d, rd, cd, p = st
            if best is None or gap < best[0]:
                best = (gap, B.copy(), m.copy(), d.copy(), trial, p)
            if gap == 0:
                break
        hist[st[0]] += 1
        if st[0] == 0:
            break
    print("search", n, "seed", seed, "starts", tried, "feasible starts", feasible,
          "feasible states scored", states, "terminal gap histogram",
          sorted(hist.items()), flush=True)
    if best is None:
        return False
    gap, B, m, d, trial, p = best
    strong, w, redundant, deg = direct(B, m)
    off = d[:, m].copy()
    np.fill_diagonal(off, False)
    assert strong == expected and len(redundant) == gap
    assert set(redundant) == set(zip(*off.nonzero()))
    assert (3, 3) not in deg and sum(a > 3 and b > 3 for a, b in deg) == p
    print("best", n, "trial (zero-based)", trial, "gap", gap, "dispensable",
          int(d.sum()), "matched dispensable", int(d[I, m].sum()),
          "high-high pairs", p, "B row masks", (B @ search.bits).tolist(),
          "matching columns", m.tolist(), flush=True)
    print("direct check: strong deletion counts", strong, "critical arcs", len(w),
          "noncritical arcs", redundant, "(out,in) degrees", deg, flush=True)
    if gap == 0:
        print("arc certificates (tail,head,deleted-vertex bitmask)", w, flush=True)
    return gap == 0

for n in (11, 12):
    if run(n):
        break
```
