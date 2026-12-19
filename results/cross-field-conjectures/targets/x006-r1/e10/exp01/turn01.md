```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
import random
import time

V = (0, 1, 2, 5)
NS = (4, 5, 6)

# Coordinates are (-B, D1, -R1, D2, -R2), all minimized.
def pareto(states):
    a = sorted(set(states))
    if len(a) < 2:
        return a
    masks = []
    for j in range(1, 5):
        d = {}
        for i, z in enumerate(a):
            d[z[j]] = d.get(z[j], 0) | (1 << i)
        acc = 0
        for v in sorted(d):
            acc |= d[v]
            d[v] = acc
        masks.append(d)
    m1, m2, m3, m4 = masks
    out = []
    for i, z in enumerate(a):
        # A distinct dominator must be lexicographically earlier.
        if not (((1 << i) - 1) & m1[z[1]] & m2[z[2]] & m3[z[3]] & m4[z[4]]):
            out.append(z)
    return out

def step(n, S, F, col):
    s, x, y = col
    x, y = s*x, s*y
    bound = -(n-2)*((S+s-1)//n)
    out = set()
    for b, d, r, e, h in F:
        do, ro = d+x, min(r, -x)
        di, ri = d-(n-1)*x, min(r, x)
        eo, ho = e+y, min(h, -y)
        ei, hi = e-(n-1)*y, min(h, y)
        ok1, ok2 = do <= -n*ro, eo <= -n*ho
        if ok1 and ok2 and b-s <= bound:
            out.add((b-s, do, ro, eo, ho))
        if b <= bound:
            if di <= -n*ri and ok2:
                out.add((b, di, ri, eo, ho))
            if ok1 and ei <= -n*hi:
                out.add((b, do, ro, ei, hi))
    return pareto(out)

def mask_verify(n, word):
    # Independent expanded-matrix check. Each row's decision diagram accepts
    # precisely its ownership masks satisfying the original prefix inequalities.
    from pysat.solvers import Solver
    m = len(word)
    rows = [[s*(x if i == 0 else y if i == 1 else 1)
             for s, x, y in word] for i in range(n)]
    clauses = [[1]]
    last = 1+n*m
    def var(i, t):
        return 2+i*m+t
    for t in range(m):
        ids = [var(i, t) for i in range(n)]
        clauses.append(ids)
        clauses.extend([-a, -b] for a, b in combinations(ids, 2))
    for i, row in enumerate(rows):
        totals = [0]
        for u in row:
            totals.append(totals[-1]+u)
        @lru_cache(None)
        def node(t, own, repair):
            nonlocal last
            if n*(own+repair) < totals[t]:
                return -1
            if t == m:
                return 1
            u = row[t]
            lo = node(t+1, own, max(repair, u))
            hi = node(t+1, own+u, max(repair, -u))
            if lo == hi:
                return lo
            last += 1
            v, bit = last, var(i, t)
            clauses.extend(([-v, bit, lo], [-v, -bit, hi]))
            return v
        clauses.append([node(0, 0, 0)])
        node.cache_clear()
    with Solver(bootstrap_with=clauses) as sol:
        sat = sol.solve()
    return sat, last, len(clauses), rows

def empty(n, word):
    print("EMPTY pooled frontier:", n, word, flush=True)
    sat, nv, nc, rows = mask_verify(n, word)
    print("expanded ownership-mask SAT:", sat, "variables:", nv,
          "clauses:", nc, "integer matrix:", rows, flush=True)
    raise SystemExit

stats = {n: Counter() for n in NS}
hist = {n: Counter() for n in NS}
loss = {n: Counter() for n in NS}
seen = {n: set() for n in NS}
hardest = {}
most_loss = {}

def probe(n, S, F, prefix):
    if prefix in seen[n]:
        return
    seen[n].add(prefix)
    quota = (n-2)*(S//n)  # S is a multiple of n; this is kL AFTER the good.
    outside = []
    for j in (1, 3):
        masks = []
        for v in V:
            bits = 0
            for i, z in enumerate(F):
                if z[j]+v <= n*max(-z[j+1], v):
                    bits |= 1 << i
            masks.append(bits)
        outside.append(masks)
    def best_B(bits):
        return -F[(bits & -bits).bit_length()-1][0]
    for ix, x in enumerate(V):
        for iy, y in enumerate(V):
            a, b = outside[0][ix], outside[1][iy]
            # Giving a good to a heterogeneous agent never hurts its recipient.
            # Pool receipt needs both outside tests; heterogeneous receipt needs
            # the nonrecipient's outside test.
            p = best_B(a & b)+1 if a & b else None
            h = best_B(a | b) if a | b else None
            options = [v for v in (p, h) if v is not None]
            if not options or max(options) < quota:
                empty(n, prefix+((1, x, y),))
            best = max(options)
            margin, lost = best-quota, -F[0][0]+1-best
            hist[n][margin] += 1
            loss[n][lost] += 1
            stats[n]["pool_forced"] += h is None or h < quota
            stats[n]["pool_impossible"] += p is None or p < quota
            record = (S, len(F), quota, p, h, prefix+((1, x, y),))
            if n not in hardest or (margin, -lost) < hardest[n][0]:
                hardest[n] = ((margin, -lost), record)
            if n not in most_loss or lost > most_loss[n][0]:
                most_loss[n] = (lost, record)

def make_word(n, trial):
    rng = random.Random(990137 + 1000003*trial + 97*n)
    signs = []
    blocks = 2 + (trial % 4 == 0)
    for _ in range(blocks):
        delta = rng.choice((-n, 0, n))
        extra = rng.randint(1, n-1)
        batch = [1]*(extra+max(0, delta)) + [-1]*(extra+max(0, -delta))
        shuffle_mode = rng.randrange(3)
        if shuffle_mode == 1:
            batch.reverse()
        elif shuffle_mode == 2:
            rng.shuffle(batch)
        signs.extend(batch)
    mode = trial % 6
    pos = (1, 2, 5)
    anchors = {(j, s): rng.choice(pos) for j in (0, 1) for s in (-1, 1)}
    word = []
    for t, s in enumerate(signs):
        xy = []
        for j in (0, 1):
            if mode == 0:
                v = rng.choice(V)
            elif mode == 1:
                v = rng.choice(pos)
            elif mode == 2:
                v = anchors[j, s] if rng.randrange(8) else rng.choice(V)
            elif mode == 3:
                v = pos[min(2, 3*t//len(signs))] if rng.randrange(5) else rng.choice(V)
            elif mode == 4:
                v = 2 if rng.randrange(6) else rng.choice(V)
            else:
                if rng.randrange(n) == 0:
                    anchors[j, s] = rng.choice(V)
                v = anchors[j, s]
            xy.append(v)
        word.append((s, *xy))
    return word

start = time.monotonic()
for trial in range(4000):
    for n in NS:
        F, S, signs_seen, prefix = [(0, 0, 0, 0, 0)], 0, set(), []
        for col in make_word(n, trial):
            F = step(n, S, F, col)
            S += col[0]
            prefix.append(col)
            signs_seen.add(col[0])
            if not F:
                empty(n, tuple(prefix))
            stats[n]["max_frontier"] = max(stats[n]["max_frontier"], len(F))
            if S % n == 0 and len(prefix) >= n and len(signs_seen) == 2:
                probe(n, S, F, tuple(prefix))
        stats[n]["words"] += 1
        stats[n]["max_m_including_probe"] = max(stats[n]["max_m_including_probe"], len(prefix)+1)
    if time.monotonic()-start > 210:
        break

for n in NS:
    print("n =", n, dict(stats[n]), "distinct mixed crossing prefixes =", len(seen[n]),
          "terminal goods tested =", sum(hist[n].values()))
    print("exact max post-jump B minus required B:", sorted(hist[n].items()))
    print("capacity lost vs unrestricted final pool receipt:", sorted(loss[n].items()))
    print("smallest-margin and largest-loss records (S, frontier, quota, pool-best, hetero-best, word):")
    print(hardest[n], most_loss[n])
```
