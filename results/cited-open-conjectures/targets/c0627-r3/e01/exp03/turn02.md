```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import math
import time
import numpy as np

# Try to certify all K6 sides, not just corners. Two universal side heights,
# 10 and 12 with the bridge unused, suffice for every pair of sides.
q = 9
E = list(combinations(range(6), 2))
P = [tuple(E.index(tuple(sorted((p[i], p[j])))) for i, j in E)
     for p in permutations(range(6))]
bits = np.array([[(s >> i) & 1 for i in range(6)] for s in range(64)],
                dtype=np.int16)
cuts = [(a, b) for a in range(64) for b in range(64) if not a & b]
A, B = np.array(cuts).T
U = 63 ^ (A | B)
I, J = np.array(E).T
inc = bits[:, I] + bits[:, J]
# Each column gives the contribution of one copy of this edge to d_{G-A}(B).
cost = (bits[B][:, I] * (1 - bits[A][:, J]) +
        bits[B][:, J] * (1 - bits[A][:, I])).astype(np.int16)
data = {}
for H in (10, 12):
    h = np.array([v for v in product(range(5), repeat=6) if sum(v) == H],
                 dtype=np.int16)
    h = h[np.argsort(((6*h-H)**2).sum(axis=1), kind="stable")]
    f = q*h
    fs = f @ bits.T
    data[H] = f, fs, (fs[:, A] - fs[:, B]).copy(order="C")

@lru_cache(None)
def split_rows(support):
    adj = [0]*6
    for t, (i,j) in enumerate(E):
        if support >> t & 1:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    cs = []
    for u in range(64):
        parts = []
        left = u
        while left:
            c = left & -left
            todo = c
            while todo:
                x = todo & -todo
                todo ^= x
                extra = adj[x.bit_length()-1] & left & ~c
                c |= extra
                todo |= extra
            parts.append(c)
            left ^= c
        cs.append(parts)
    rows = np.array([i for i,u in enumerate(U) if len(cs[u]) >= 2], dtype=int)
    parts = np.array([(cs[U[i]] + [0]*6)[:6] for i in rows],
                     dtype=int).reshape(-1,6)
    return rows, parts

def attained(m, needed):
    m = np.array(m, dtype=np.int16)
    deg = inc[[1,2,4,8,16,32]] @ m
    ub = sum(int(d)//q for d in deg)
    const = cost @ m
    support = sum(1 << t for t in range(15) if m[t])
    rows, parts = split_rows(support)
    parity = None
    yes = set()
    for H in needed:
        if ub < H:
            continue
        f, fs, delta = data[H]
        idx = np.flatnonzero((f <= deg).all(axis=1))
        for start in range(0, len(idx), 24):
            ix = idx[start:start+24]
            lhs = delta[ix] + const
            ok = (lhs >= 0).all(axis=1)
            if not ok.any():
                continue
            if len(rows):
                if parity is None:
                    adj = np.zeros((6,6), dtype=np.int16)
                    adj[I,J] = adj[J,I] = m
                    cross = bits @ adj @ bits.T
                    parity = cross[parts, B[rows,None]]
                odd = ((fs[ix[ok]][:,parts] + parity) & 1).sum(axis=2)
                if not (lhs[ok][:,rows] >= odd).all(axis=1).any():
                    continue
            # For zero or one component, lhs >= 0 already suffices:
            # lhs and the odd-component count have the same parity.
            yes.add(H)
            break
    return yes

@lru_cache(None)
def ways(n, r, d):
    if r < 0 or r > n*d:
        return 0
    if n == 0:
        return int(r == 0)
    return sum(ways(n-1, r-j, d) for j in range(min(r,d)+1))

@lru_cache(maxsize=150000)
def move(p, mask):
    out = 0
    while mask:
        x = mask & -mask
        mask ^= x
        out |= 1 << P[p][x.bit_length()-1]
    return out

deadline = time.monotonic() + 235
nodes = 0
covered = 0
failed = 0
examples = []
prunes = Counter()
class Stop(Exception):
    pass

def search(fixed, free, r, d, group, multiplicity, needed):
    global nodes, covered, failed
    nodes += 1
    if nodes % 256 == 0 and time.monotonic() >= deadline:
        raise Stop
    n = len(free)
    d = min(d, r)
    assert 0 <= r <= n*d
    m = list(fixed)
    for i in free:
        m[i] = 8-d
    missing = needed - attained(m, needed)
    if not missing:
        covered += multiplicity * ways(n, r, d)
        prunes[d] += 1
        return
    if r == n*d:
        failed += multiplicity
        if len(examples) < 3:
            examples.append((m, sorted(missing)))
        return
    # Classify by exactly which free edges have deficit d. Equivalent
    # subsets under the stabilizer are processed once with their orbit size.
    for k in range(min(n,r//d)+1):
        if r-k*d > (n-k)*(d-1):
            continue
        seen = set()
        for choice in combinations(free,k):
            mask = sum(1 << i for i in choice)
            if mask in seen:
                continue
            if k and len(group)>1:
                images = [move(p, mask) for p in group]
                orb = set(images)
                seen.update(orb)
                sub = tuple(p for p,v in zip(group,images) if v == mask)
                mult = len(orb)
            else:
                sub, mult = group, 1
            g = list(fixed)
            for i in choice:
                g[i] = 8-d
            rest = tuple(i for i in free if not (mask >> i & 1))
            search(g, rest, r-k*d, d-1, sub, multiplicity*mult, missing)

total = ways(15,27,8)
try:
    search([None]*15, tuple(range(15)), 27, 8, tuple(range(720)), 1, {10,12})
    assert covered + failed == total
    status = "exhaustive"
except Stop:
    status = "partial (time budget)"
print(status, "labelled K6 sides of total capacity 93:", total,
      "certified both heights using b=0:", covered,
      "missing at least one:", failed, "unprocessed:", total-covered-failed)
print("prefix classes tested:", nodes, "positive boxes by tail deficit bound:",
      sorted(prunes.items()), "first actual sides missing a height:", examples)
```
