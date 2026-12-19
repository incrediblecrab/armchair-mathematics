```python
from collections import Counter, deque
from fractions import Fraction
from functools import cache, lru_cache
from math import lcm
import random

M, X, FULL = 12, 11, 4095
ID = tuple(range(M))
BIT = tuple(1 << g for g in ID)

@lru_cache(maxsize=32768)
def neighbors(r):
    return tuple(r[:c] + (r[c+1], r[c]) + r[c+2:] for c in range(M-1))

@lru_cache(maxsize=131072)
def rr(a, b):
    used = own = p = q = 0
    for _ in range(6):
        while used & BIT[a[p]]:
            p += 1
        z = BIT[a[p]]
        own |= z
        used |= z
        p += 1
        while used & BIT[b[q]]:
            q += 1
        used |= BIT[b[q]]
        q += 1
    return own

def menu(st, i):
    a, b = st
    return ((rr(a, b),) + tuple(rr(t, b) for t in neighbors(a)) if i == 0 else
            (FULL ^ rr(a, b),) + tuple(FULL ^ rr(a, t) for t in neighbors(b)))

@lru_cache(maxsize=16384)
def solve(rows):
    # Each row (A,b) means A*w >= b. Substitute w=1+z, z>=0.
    # Initial basic slacks are sum(A)-b + A*z. Exact feasibility by
    # dual simplex with zero objective and Bland's pivot rule.
    n = M-1
    D = [[sum(a)-b, *a] for a, b in sorted(rows)]
    basic = list(range(n, n+len(D)))
    nonbasic = list(range(n))
    while True:
        r = min((i for i, t in enumerate(D) if t[0] < 0),
                key=basic.__getitem__, default=None)
        if r is None:
            w = [Fraction(1)] * n
            for var, t in zip(basic, D):
                if var < n:
                    w[var] += t[0]
            assert min(w) >= 1
            assert all(sum(x*y for x, y in zip(a, w)) >= b for a, b in rows)
            return tuple(w)
        j = min((j for j in range(n) if D[r][1+j] > 0),
                key=nonbasic.__getitem__, default=None)
        if j is None:
            return None
        h = j+1
        inv = 1 / Fraction(D[r][h])
        pivot = [-x*inv for x in D[r]]
        pivot[h] = inv
        for i, t in enumerate(D):
            if i != r and t[h]:
                f = t[h]
                t[h] = 0
                D[i] = [x+f*y for x, y in zip(t, pivot)]
        D[r] = pivot
        basic[r], nonbasic[j] = nonbasic[j], basic[r]

def experiment(k, truth2):
    root = (ID, truth2)
    tops = [[sum(BIT[g] for g in t[:h]) for h in range(1, M)] for t in root]

    @cache
    def counts(i, s):
        return tuple((s & h).bit_count() for h in tops[i])

    states, ids, edges, reverse, tails = [root], {root: 0}, [], [[]], set()
    for u, st in enumerate(states):
        row = []
        for i in (0, 1):
            scores = menu(st, i)
            old = counts(i, scores[0])
            for c, (t, mask) in enumerate(zip(neighbors(st[i]), scores[1:]), 1):
                if scores[0] == mask or (i == 1 and t.index(X) not in (k-1, k)):
                    continue
                if not any(y > x for x, y in zip(old, counts(i, mask))):
                    continue
                nxt = (t, st[1]) if i == 0 else (st[0], t)
                if nxt not in ids:
                    ids[nxt] = len(states)
                    states.append(nxt)
                    reverse.append([])
                v = ids[nxt]
                up = i == 1 and t.index(X) < st[1].index(X)
                row.append((v, i, c, up))
                if up:
                    tails.add(u)
                else:
                    reverse[v].append(u)
        edges.append(row)

    if not tails:
        return None
    # Starting in the upper slot, the first up necessarily follows a down.
    # Only retain prefixes that can reach an up without an earlier up.
    useful = set(tails)
    queue = deque(tails)
    while queue:
        for u in reverse[queue.popleft()]:
            if u not in useful:
                useful.add(u)
                queue.append(u)
    assert 0 in useful

    @cache
    def edge_rows(u, i, c):
        scores = menu(states[u], i)  # stay and ALL 11 cuts, even out of window
        win = counts(i, scores[c])
        rows = set()
        for j, mask in enumerate(scores):
            a = tuple(y-x for y, x in zip(win, counts(i, mask)))
            b = int(j == 0)
            if min(a) >= 0 and sum(a) >= b:
                continue  # automatic under w>=1
            rows.add((a, b))
        return frozenset(rows)

    def bfs(joint):
        empty = frozenset()
        queue = deque([(0, empty, empty, ())])
        seen = {(0, empty, empty)}
        while queue:
            u, A, B, path = queue.popleft()
            for v, i, c, up in edges[u]:
                if not up and v not in useful:
                    continue
                rows = edge_rows(u, i, c)
                old = (A, B)[i]
                union = old | rows if joint else rows
                if solve(union) is None:
                    continue
                a, b = ((union, B) if i == 0 else (A, union)) if joint else (A, B)
                step = (i+1, c)
                if up:
                    return path + (step,), (a, b)
                key = (v, a, b)
                if key not in seen:
                    seen.add(key)
                    queue.append((*key, path + (step,)))
        return None

    local = bfs(False)
    joint = bfs(True) if local is not None else None
    return len(useful), local, joint

rng = random.Random(31512)
ps, seen = [], set()
while len(ps) < 256:
    p = tuple(rng.sample(range(11), 11))
    if p not in seen:
        seen.add(p)
        ps.append(p)

witnesses = []
for k in (1, 3, 5):
    totals = Counter()
    for sample, p in enumerate(ps):
        # Turn 1 found no crossing at all from any lower-slot truth.
        b = p[:k-1] + (X,) + p[k-1:]
        res = experiment(k, b)
        if res is None:
            continue
        useful, local, joint = res
        totals["ordinal"] += 1
        totals["all_edges_individually_best"] += int(local is not None)
        totals["common_utilities"] += int(joint is not None)
        print("upper slot/sample/prefix-corridor states/shortest individually feasible/"
              "shortest jointly feasible:",
              k, sample, useful, len(local[0]) if local else None,
              len(joint[0]) if joint else None, flush=True)
        if joint:
            path, systems = joint
            utilities = []
            for t, rows in zip((ID, b), systems):
                w = solve(rows)
                scale = lcm(*(x.denominator for x in w))
                gaps = [int(x*scale) for x in w]
                by_item = [0]*M
                for j, g in enumerate(t[:-1]):
                    by_item[g] = sum(gaps[j:])
                utilities.append(tuple(by_item))
            witnesses.append((len(path), k, sample, b, path, tuple(utilities)))
    print("window", (k, k+1), dict(totals), flush=True)

if witnesses:
    _, k, sample, b, path, utilities = min(witnesses)
    r = [ID, b]
    print("SHORTEST FIXED-UTILITY REVERSAL:", "truths", r, "utilities by item", utilities)
    print("sample", sample, "window", (k, k+1), "path", path)
    visited = {tuple(r)}
    for agent, cut in path:
        i = agent-1
        scores = [sum(utilities[i][g] for g in ID if s & BIT[g])
                  for s in menu(tuple(r), i)]
        assert scores[cut] == max(scores) and scores[cut] > scores[0]
        r[i] = neighbors(r[i])[cut-1]
        print("agent/cut/x-slot-after/stay-and-all-cuts:", agent, cut, r[1].index(X)+1, scores)
        assert tuple(r) not in visited
        visited.add(tuple(r))
else:
    print("No jointly feasible down-then-up prefix among the sampled truths.")
```
