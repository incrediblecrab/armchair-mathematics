```python
from itertools import combinations_with_replacement, islice
from math import comb
from time import monotonic

import numpy as np
from scipy.sparse import csr_matrix

def partitions(n, q):
    out = [()]
    for _ in range(n):
        out = [p + (x,) for p in out
               for x in range(min(q, max(p, default=-1) + 2))]
    return out

def canon(p):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in p)

def game_table(d, q, m):
    # The first label moves, then rotates to the end of the turn order.
    n = m + 1
    P, E = partitions(n, q), partitions(n + 1, q)
    idx = {p: i for i, p in enumerate(P)}
    old = np.array([idx[p[:-1]] for p in E])
    new = np.array([idx[canon(p[1:])] for p in E])
    diff = np.array([p[0] != p[-1] for p in E])
    size = comb(len(P) + d - 1, d)
    tables = [np.array([comb(a+i, i+1) for a in range(len(P))],
                       dtype=np.int64) for i in range(d)]

    def rank(A):
        A = np.sort(A, axis=1)
        return sum(t[A[:, i]] for i, t in enumerate(tables)).astype(np.int32)

    S = np.array(list(combinations_with_replacement(range(len(P)), d)))
    ids = rank(S)
    chars = np.array(P)[S]
    captured = []
    for r in range(n):
        arr = np.zeros(size, dtype=bool)
        arr[ids] = np.any(np.all(chars[:, :, r, None] ==
                                 np.delete(chars, r, axis=2), axis=1), axis=1)
        captured.append(arr)
    starts = np.empty(size, dtype=np.int32)
    groups = {}
    for i, s in zip(ids, S):
        shape = tuple(sorted(P[a][:-1] for a in s))
        starts[i] = groups.setdefault(shape, len(groups))

    total = comb(len(E) + d - 1, d)
    src, dst = np.empty(total, np.int32), np.empty(total, np.int32)
    dist = np.empty(total, np.uint8)
    it = combinations_with_replacement(range(len(E)), d)
    for off in range(0, total, 40000):
        A = np.array(list(islice(it, 40000)))
        sl = slice(off, off+len(A))
        src[sl], dst[sl], dist[sl] = rank(old[A]), rank(new[A]), diff[A].sum(axis=1)
    return size, captured, starts, len(groups), src, dst, dist

def solve(table, mask, d):
    size, captured, starts, ng, src, dst, dist = table
    allowed = np.array([True] + [bool(mask & (1 << j)) for j in range(d)])
    ok = allowed[dist]
    A = csr_matrix((np.ones(np.count_nonzero(ok), dtype=bool),
                    (src[ok], dst[ok])), shape=(size, size))
    m = len(captured)-1
    W = captured[m].copy()  # cop 0 is next; robber is last
    rounds = 0
    while True:
        # Back up one whole round. At robber phase the robber is label 0.
        V = captured[0] | ~(A @ ~W)
        for r in range(1, m+1):
            V = captured[r] | (A @ V)
        if np.array_equal(V, W):
            break
        assert np.all(~W | V)
        W = V
        rounds += 1
    escape_starts = np.unique(starts[~W]).size
    return escape_starts < ng, rounds, size - np.count_nonzero(W), escape_starts, ng

t = monotonic()
for d in range(1, 6):
    status = {q: {s: 0 for s in range(1, 1 << d)} for q in (3, 4, 5)}
    for m in (1, 2, 3):
        for q in range(3, m+3):
            qs = [x for x in status if min(x, m+2) == q]
            pending = sorted({s for x in qs for s, v in status[x].items() if not v})
            if not pending:
                continue
            table = game_table(d, q, m)
            worst = (0, 0)
            for s in pending:
                win, rounds, ev, es, ng = solve(table, s, d)
                assert win == (ev == 0)  # independently check initial quantifiers
                if win:
                    for x in qs:
                        if not status[x][s]:
                            status[x][s] = m
                else:
                    worst = max(worst, (ev, s))
            print("game", (d,q,m), "states",table[0],"tested",len(pending),
                  "largest losing orbit count and mask",worst,flush=True)
            del table
    for q, results in status.items():
        print("d,q",d,q,"masks by exact c (0 means c>3):",
              {v:[s for s in results if results[s]==v] for v in (1,2,3,0)},
              flush=True)
    print("seconds",round(monotonic()-t,2),flush=True)
```
