```python
import itertools
import random
import time
from collections import Counter
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def transpose(a):
    t = [0] * len(a)
    for i, row in enumerate(a):
        for j in bits(row):
            t[j] |= 1 << i
    return t

# Called after deleting uv from a graph known to be 4-strong.
# The deletion is safe iff there are four internally disjoint u-v detours.
def safe(a, t, u, v, full):
    first, last = a[u], t[v]
    common = first & last
    k = 4 - common.bit_count()
    if k <= 0:
        return True
    # A two-hop detour can always be reserved: shorten whichever path uses
    # its internal vertex, or add that detour if no path uses the vertex.
    allowed = full & ~(common | (1 << u) | (1 << v))

    def test(av, k):
        f, goal = first & av, last & av
        if min(f.bit_count(), goal.bit_count()) < k:
            return False
        layers = [f]
        seen = f
        while not (f & goal):
            g = 0
            for i in bits(f):
                g |= a[i]
            f = g & av & ~seen
            if not f:
                return False
            seen |= f
            layers.append(f)
        if k == 1:
            return True
        x = (f & goal) & -(f & goal)
        path = x
        for layer in reversed(layers[:-1]):
            z = t[x.bit_length() - 1] & layer
            x = z & -z
            path |= x
        # Every separator hits this path. A separator of size <k exists
        # iff some internal x leaves a separator of size <k-1 after deleting x.
        return all(test(av ^ (1 << i), k - 1) for i in bits(path))

    return test(allowed, k)

def seed(n, mode, trial):
    rng = random.Random(160000000 * n + 1000000 * mode + trial)
    full = (1 << n) - 1
    if mode == 0:
        a = [full ^ (1 << i) for i in range(n)]
        arcs = [(i, j) for i in range(n) for j in bits(a[i])]
        rng.shuffle(arcs)
    else:
        # Two complete directed blocks, with four disjoint links each way.
        # This host is 4-strong even when incoming and outgoing ports differ.
        blocks = [list(range(n // 2)), list(range(n // 2, n))]
        a = [0] * n
        tails, heads = [], []
        for b in blocks:
            bm = sum(1 << i for i in b)
            for i in b:
                a[i] = bm ^ (1 << i)
            p = rng.sample(b, 4)
            if mode == 1:
                q = rng.sample(b, 4)
            else:
                swaps = rng.randrange(3)
                q = rng.sample(p, 4 - swaps) + rng.sample([i for i in b if i not in p], swaps)
            rng.shuffle(q)
            tails.append(p)
            heads.append(q)
        for side in range(2):
            for i, j in zip(tails[side], heads[1 - side]):
                a[i] |= 1 << j
        arcs = [(i, j) for i in range(n) for j in bits(a[i])]
        rng.shuffle(arcs)
        if mode == 2:
            highout = set(tails[0] + tails[1])
            highin = set(heads[0] + heads[1])
            arcs.sort(key=lambda e: (e[0] in highout) != (e[1] in highin))
    t = transpose(a)
    for u, v in arcs:
        if a[u].bit_count() == 4 or t[v].bit_count() == 4:
            continue
        a[u] ^= 1 << v
        t[v] ^= 1 << u
        if not safe(a, t, u, v, full):
            a[u] |= 1 << v
            t[v] |= 1 << u
    return a, t

pop = np.array([i.bit_count() for i in range(65536)], dtype=np.int16)
subsets = {n: np.arange(1 << n, dtype=np.uint32) for n in (15, 16)}

def unions(rows):
    z = np.zeros(1 << len(rows), dtype=np.uint32)
    for i, r in enumerate(rows):
        m = 1 << i
        z[m:2*m] = z[:m] | r
    return z

def repair(a, t):
    n = len(a)
    G = [r | (1 << i) for i, r in enumerate(a)]
    h = n // 2
    N = (unions(G[h:])[:, None] | unions(G[:h])[None, :]).ravel()
    ss = subsets[n]
    valid = (pop[ss] > 0) & (pop[ss] <= n - 4)
    slack = pop[N] - pop[ss] - 4
    assert not np.any(valid & (slack < 0))
    tight = ss[valid & (slack == 0)]
    R = 0
    for i in range(n):
        # Deleting ii reduces |N(T)| exactly when T contains i but no
        # other row incident with column i. Only tight T can then fail.
        if not np.any(((tight & (1 << i)) != 0) & ((tight & t[i]) == 0)):
            R |= 1 << i
    lowcols = sum(1 << j for j in range(n) if t[j].bit_count() == 4)
    assert not (R & lowcols)
    adj = [(0 if R >> i & 1 else G[i] & ~R &
            (~lowcols if a[i].bit_count() == 4 else -1)) for i in range(n)]
    owner = [-1] * n
    def aug(i, seen):
        for j in bits(adj[i]):
            if j in seen:
                continue
            seen.add(j)
            if owner[j] < 0 or aug(owner[j], seen):
                owner[j] = i
                return True
        return False
    m = sum(aug(i, set()) for i in range(n) if not (R >> i & 1))
    d = n - R.bit_count() - m
    U = sum(1 << i for i in range(n) if not (R >> i & 1) and i not in owner)
    while True:
        V = 0
        for i in bits(U):
            V |= adj[i]
        W = U
        for j in bits(V):
            if owner[j] >= 0:
                W |= 1 << owner[j]
        if W == U:
            break
        U = W
    assert U.bit_count() - V.bit_count() == d
    match = sorted((i, j) for j, i in enumerate(owner) if i >= 0)
    return d, R, m, U, V, match

def reachable(a, u, live):
    seen = f = 1 << u
    while f:
        g = 0
        for i in bits(f):
            g |= a[i]
        f = g & live & ~seen
        seen |= f
    return seen

def certify(a):
    n = len(a)
    full = (1 << n) - 1
    t = transpose(a)
    deletions = [sum(1 << i for i in s) for h in range(4)
                 for s in itertools.combinations(range(n), h)]
    for s in deletions:
        live = full ^ s
        u = (live & -live).bit_length() - 1
        assert reachable(a, u, live) == reachable(t, u, live) == live
    witnesses = []
    for u, row in enumerate(a):
        for v in bits(row):
            a[u] ^= 1 << v
            if row.bit_count() == 4:
                s = a[u]
            elif t[v].bit_count() == 4:
                s = t[v] ^ (1 << u)
            else:
                s = next(s for s in deletions if not s & ((1 << u) | (1 << v))
                         and not reachable(a, u, full ^ s) & (1 << v))
            assert s.bit_count() <= 3 and not s & ((1 << u) | (1 << v))
            assert not reachable(a, u, full ^ s) & (1 << v)
            witnesses.append((u, v, s))
            a[u] = row
    return len(deletions), witnesses

def run():
    start = time.monotonic()
    stats = {(n, mode): [0, Counter(), Counter()] for n in (15, 16) for mode in range(3)}
    best = {}
    for trial in range(5000):
        for n in (15, 16):
            for mode in range(3):
                a, t = seed(n, mode, trial)
                st = stats[n, mode]
                st[0] += 1
                low = sum(x.bit_count() == 4 for x in a + t)
                st[1][low] += 1
                if low > n:
                    continue
                d, R, m, U, V, match = repair(a, t)
                st[2][d] += 1
                if n not in best or d < best[n][0]:
                    c, w = certify(a)
                    best[n] = (d, mode, trial, list(a), low, list(bits(R)), m,
                               list(bits(U)), list(bits(V)), match, c, len(w))
                if d == 0:
                    p = dict(match + [(i, i) for i in bits(R)])
                    D = [sum(1 << j for j in range(n) if i != j and
                             ((a[i] | (1 << i)) >> p[j]) & 1) for i in range(n)]
                    dt = transpose(D)
                    assert all(min(x.bit_count(), y.bit_count()) >= 4 and
                               max(x.bit_count(), y.bit_count()) > 4 for x, y in zip(D, dt))
                    print("COUNTEREXAMPLE", n, "seed", a, "row->column", p,
                          "contraction masks", D, "certificate", certify(D), flush=True)
                    return
        if time.monotonic() - start > 240:
            break
    for (n, mode), (count, lows, ds) in stats.items():
        print("n/mode", n, mode, "seeds", count, "lowest degree-5-copy count", min(lows),
              "passing", sum(ds.values()), "deficiencies", sorted(ds.items()))
    print("best by order: (d,mode,trial,outmasks,lowcount,forced,m,HallRows,HallCols,"
          "residualMatching,deletionChecks,criticalArcs)", best, flush=True)

run()
```
