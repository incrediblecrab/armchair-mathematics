```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import exp
from random import Random
from time import monotonic
import numpy as np
from scipy.optimize import linear_sum_assignment

def ones(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def direct(rows, m):
    n = len(rows)
    full = (1 << n) - 1
    out = [sum(1 << v for v in range(n) if u != v and rows[u] >> m[v] & 1)
           for u in range(n)]
    def reach(u, S):
        q = seen = 1 << u
        while q:
            b = q & -q
            q ^= b
            z = out[b.bit_length()-1] & ~(S | seen)
            seen |= z
            q |= z
        return seen
    sets = [sum(1 << i for i in t) for k in range(3)
            for t in combinations(range(n), k)]
    strong = Counter()
    for S in sets:
        if all(reach(u, S) == full ^ S for u in ones(full ^ S)):
            strong[S.bit_count()] += 1
    critical, redundant = [], []
    for u in range(n):
        for v in ones(out[u]):
            out[u] ^= 1 << v
            for S in sets:
                if not S & (1 << u | 1 << v) and not reach(u, S) & (1 << v):
                    critical.append((u, v, S))
                    break
            else:
                redundant.append((u, v))
            out[u] ^= 1 << v
    deg = [(x.bit_count(), sum(y >> u & 1 for y in out)) for u, x in enumerate(out)]
    return dict(strong), critical, redundant, deg

def experiment(n, seconds=119):
    rng = Random(621830+n)
    I = np.arange(n)
    bits = 1 << I
    full = (1 << n)-1
    pop = np.array([s.bit_count() for s in range(1 << n)], dtype=np.int16)
    req = np.where((pop >= 1) & (pop <= n-3), pop+3, 0)
    interior = (pop >= 2) & (pop <= n-4)
    U = np.zeros(1 << n, dtype=np.int32)

    @lru_cache(maxsize=24000)
    def assess(rows):
        A = np.asarray(rows)
        B = (A[:, None] & bits) != 0
        rd, cd = pop[A], B.sum(0)
        if rd.min() < 4 or cd.min() < 4:
            return None
        highr, highc = rd > 4, cd > 4
        p = int(highr.sum()+highc.sum())-n
        if p < 1:
            return None
        for i, row in enumerate(rows):
            b = 1 << i
            U[b:2*b] = U[:b] | row
        counts = pop[U]
        if (counts < req).any():
            return None
        tight = np.flatnonzero(interior & (counts == req))
        hcm = int(bits @ highc)
        d = [0]*n
        for i in np.flatnonzero(highr).tolist():
            z = rows[i] & hcm
            if z and tight.size:
                b = 1 << i
                t = tight[(tight & b) != 0]
                if t.size:
                    z &= int(np.bitwise_and.reduce(U[t ^ b]))
            d[i] = z
        allowed = B & (highr[:, None] | highc)
        dm = (np.array(d)[:, None] & bits) != 0
        _, m = linear_sum_assignment(np.where(allowed, np.where(dm, 0, 1), n+2))
        if not allowed[I, m].all():
            return None
        g = sum(x.bit_count() for x in d)-int(dm[I, m].sum())
        return g, tuple(d), tuple(m.tolist()), p, len(tight)

    def parents():
        # All parents have both shore degrees six, hence decompose into six
        # edge-disjoint perfect matchings. Block parents have sparse cuts.
        for steps in [(0,1,2,3,4,5), (0,1,2,3,4,6), (0,1,2,3,5,6)]:
            yield 'band', tuple(sum(1 << ((i+j)%n) for j in steps) for i in range(n))
        a = n-6
        for variant in range(14):
            rows = [(1 << a)-1]*a + [full ^ ((1 << a)-1)]*6
            if a == 5:
                holes = ([(i, i) for i in range(5)] if variant == 0 else
                         rng.sample([(i,j) for i in range(6) for j in range(6)], 5))
                src, dst = list(range(5)), list(range(5))
                rng.shuffle(src)
                rng.shuffle(dst)
                for (i,j), x, y in zip(holes, src, dst):
                    rows[a+i] ^= 1 << (a+j)
                    rows[x] |= 1 << (a+j)
                    rows[a+i] |= 1 << y
            else:
                t = 3 + variant % 4
                x, y = rng.sample(range(6), t), rng.sample(range(6), t)
                for i in range(t):
                    rows[i] ^= 1 << i
                    rows[a+i] ^= 1 << (a+i)
                for i, j in enumerate(sorted(range(t), key=x.__getitem__)):
                    rows[i] |= 1 << (a+j)
                for i, j in enumerate(sorted(range(t), key=y.__getitem__)):
                    rows[a+i] |= 1 << j
            yield 'two-block', tuple(rows)
        if n == 12:
            for v in range(4):
                rows = []
                for block in range(3):
                    perm = rng.sample(range(4), 4)
                    offset = 1 if v % 2 == 0 else 2
                    for i in range(4):
                        dest = 4*((block+1)%3)
                        rows.append((15 << (4*block)) | (1 << (dest+perm[i])) |
                                    (1 << (dest+perm[(i+offset)%4])))
                yield 'three-block', tuple(rows)

    pool = [(kind, P) for kind, P in parents() if assess(P) is not None]
    assert pool
    def energy(st):
        return st[0] - 0.012*min(st[4], 55)
    def pick(mask):
        return rng.choice(tuple(ones(mask)))
    def change(rows, i, mask):
        return rows[:i] + (rows[i] ^ mask,) + rows[i+1:]
    def fresh(P):
        r, st = P, assess(P)
        order = [(i,j) for i in range(n) for j in ones(P[i])]
        rng.shuffle(order)
        for i,j in order:
            if st[1][i] >> j & 1:
                r2 = change(r, i, 1 << j)
                s2 = assess(r2)
                if s2 is not None:
                    r, st = r2, s2
        return r, st

    best_parent = {}
    kindbest = {}
    hist = Counter()
    proposed = feasible = accepted = epochs = 0
    best = None
    deadline = monotonic()+seconds
    while epochs < 6000 and monotonic() < deadline:
        idx = epochs % len(pool)
        kind, P = pool[idx]
        if idx not in best_parent or rng.random() < 0.35:
            r, st = fresh(P)
        else:
            r = best_parent[idx]
            st = assess(r)
        E = energy(st)
        T0 = rng.choice((0.55, 0.85, 1.3, 1.9))
        length = rng.randrange(650, 1400)
        eg = st[0]
        for step in range(length+1):
            if best is None or (st[0], E) < (best[0], best[1]):
                best = (st[0], E, r, st, idx)
            if idx not in best_parent or E < energy(assess(best_parent[idx])):
                best_parent[idx] = r
            if not best[0]:
                break
            mode = rng.randrange(100)
            i = rng.randrange(n)
            if mode < 16:
                mask = st[1][i]
                if not mask:
                    continue
                r2 = change(r, i, 1 << pick(mask))
            elif mode < 72:
                missing = P[i] ^ r[i]
                if not missing:
                    continue
                j = pick(missing)
                b = 1 << j
                if mode < 29:
                    r2 = change(r, i, b)
                elif mode < 51:
                    r2 = change(r, i, b | (1 << pick(r[i])))
                else:
                    h = rng.choice([l for l in range(n) if r[l] & b])
                    r2 = change(change(r, i, b), h, b)
            else:
                h = rng.randrange(n)
                lft = r[i] & P[h] & ~r[h]
                rgt = r[h] & P[i] & ~r[i]
                if not lft or not rgt:
                    continue
                mask = (1 << pick(lft)) | (1 << pick(rgt))
                r2 = change(change(r, i, mask), h, mask)
            proposed += 1
            s2 = assess(r2)
            if s2 is None:
                continue
            feasible += 1
            E2 = energy(s2)
            T = T0 * (0.055 ** (step/length))
            if E2 > E and rng.random() >= exp((E-E2)/T):
                continue
            accepted += 1
            r, st, E = r2, s2, E2
            eg = min(eg, st[0])
        if best is None or (st[0], E) < (best[0], best[1]):
            best = (st[0], E, r, st, idx)
        kindbest[kind] = min(eg, kindbest.get(kind, 10**4))
        hist[eg] += 1
        epochs += 1
        if not best[0]:
            break

    gap, _, rows, st, idx = best
    _, d, m, p, nt = st
    kind, P = pool[idx]
    strong, w, redundant, deg = direct(rows, m)
    off = {(i,j) for i in range(n) for j in range(n) if i != j and d[i] >> m[j] & 1}
    assert strong == {0:1, 1:n, 2:n*(n-1)//2} and set(redundant) == off
    assert len(redundant) == gap and (3,3) not in deg and sum(a>3 and b>3 for a,b in deg) == p
    assert all(not x & ~y for x,y in zip(rows,P))
    mat = (np.array(P)[:, None] & bits) != 0
    perms = []
    for _ in range(6):
        a,b = linear_sum_assignment(~mat)
        assert mat[a,b].all()
        perms.append(b.tolist())
        mat[a,b] = False
    assert not mat.any()
    print("order", n, "seed", 621830+n, "expanding parents", Counter(k for k,_ in pool),
          "epochs", epochs, "proposed/feasible/accepted", (proposed, feasible, accepted),
          "epoch minimum gaps", sorted(hist.items()), "best by parent class", kindbest, flush=True)
    print("best parent", kind, P, "thinned rows", rows, "matching", m, "dispensable masks", d,
          "gap", gap, "p", p, "interior tight sets", nt, flush=True)
    print("direct strong", strong, "critical", len(w), "noncritical", redundant,
          "degrees (out,in)", deg, flush=True)
    if gap == 0:
        print("six matchings of parent", perms, "arc witnesses (tail,head,S-mask)", w, flush=True)
    return gap

for n in (11, 12):
    if experiment(n) == 0:
        break
```
