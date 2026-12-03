```python
from collections import Counter
from functools import lru_cache
import time
import networkx as nx

pc = int.bit_count
FULL = 127
START = (FULL,) * 7
DEG = (3, 3, 3, 4, 4, 4, 4)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def transpose(F):
    return tuple(sum(1 << i for i in range(7) if F[i] & (1 << j))
                 for j in range(7))

def tr_edges(m):
    return sum(1 << (7 * (e % 7) + e // 7) for e in bits(m))

def forests():
    types = [(1, 0, (0,)), (0, 1, ())]
    for n in range(2, 12):
        for T in nx.nonisomorphic_trees(n):
            col = nx.bipartite.color(T)
            def rooted(v, parent):
                return "(" + "".join(sorted(rooted(w, v) for w in T[v]
                                            if w != parent)) + ")"
            seen = set()
            for color in (0, 1):
                L = sorted(v for v in T if col[v] == color)
                R = sorted(set(T) - set(L))
                if max(len(L), len(R)) > 7:
                    continue
                key = min(rooted(v, None) for v in L)
                if key in seen:
                    continue
                seen.add(key)
                rows = tuple(sum(1 << j for j, w in enumerate(R) if w in T[v])
                             for v in L)
                types.append((len(L), len(R), rows))
    types.sort(key=lambda t: (t[0] + t[1], t))
    def visit(start, rows, nr, nc, rem):
        if not rem:
            if nr == nc == 7:
                yield rows
            return
        for t in range(start, len(types)):
            r, c, data = types[t]
            if (r + c) * rem > 14 - nr - nc:
                break
            if nr + r <= 7 and nc + c <= 7:
                yield from visit(t, rows + tuple(x << nc for x in data),
                                 nr + r, nc + c, rem - 1)
    yield from visit(0, (), 0, 0, 4)

# Exact b-matching min-cut test: for every high-row subset S, its demand
# is at most sum_j min(low demand_j, number of its allowed rows at j).
# Byte lanes are independent: all unshifted supply/demand values are 0..25.
GUARD = int.from_bytes(bytes([128]) * 128, "little")
CAP = {d: tuple(int.from_bytes(bytes(min(d, pc(m & s)) for s in range(128)),
                               "little") for m in range(128)) for d in (3, 4)}

@lru_cache(None)
def demand(d):
    return int.from_bytes(bytes(sum(d[i] for i in bits(s)) for s in range(128)),
                          "little")

def flow(d, state):
    supply = sum(CAP[t][m] for t, m in zip(DEG, state))
    return ((GUARD + supply - demand(d)) & GUARD) == GUARD

def margins(F):
    return tuple(5 - pc(m) for m in F)

@lru_cache(None)
def projections(F):
    T = transpose(F)
    d = margins(F)
    opts = []
    for U in range(1, 128):
        H = sum(1 << j for j in range(7) if T[j] & U)
        q = 4 + pc(H) - pc(U)
        if not 0 <= q <= 7:
            continue
        cover = sum(1 << (7 * i + j) for j in bits(H) if pc(T[j] & U) == 1
                    for i in bits(T[j] & U))
        if not cover:
            continue
        ps = []
        for p in range(max(0, q - 4), min(3, q) + 1):
            if q and q + 3 > 7 - pc(U) + p:
                continue
            Q = ((1 << p) - 1) | (((1 << (q - p)) - 1) << 3)
            state = tuple(FULL ^ U if (Q >> j) & 1 else FULL for j in range(7))
            if flow(d, state):
                ps.append(p)
        if ps:
            opts.append((U, q, tuple(ps), cover))
    return tuple(opts)

def covered(opts):
    c = 0
    for *_, m in opts:
        c |= m
    return c

def prepare(F, reverse):
    d = margins(F)
    opts = []
    byedge = {}
    for U, q, ps, c in projections(F):
        if reverse:
            c = tr_edges(c)
        Qs = tuple(Q for Q in range(128) if pc(Q) == q and pc(Q & 7) in ps)
        idx = len(opts)
        opts.append((U, q, ps, c, Qs))
        for e in bits(c):
            byedge.setdefault(e, []).append(idx)

    @lru_cache(None)
    def feasible(S):
        return flow(d, S)

    @lru_cache(None)
    def forced(S):
        c = 0
        for U, q, ps, cover, _ in opts:
            a = sum(not (m & U) for m in S[:3])
            b = sum(not (m & U) for m in S[3:])
            if any(p <= a and q - p <= b for p in ps):
                c |= cover
        return c

    @lru_cache(None)
    def impose(S, idx):
        U, _, _, _, Qs = opts[idx]
        states = set()
        for Q in Qs:
            V = [m & ~U if Q & (1 << j) else m for j, m in enumerate(S)]
            states.add(tuple(sorted(V[:3]) + sorted(V[3:])))
        return tuple(sorted(s for s in states if feasible(s)))

    @lru_cache(None)
    def advance(S, e):
        return tuple(sorted({s for idx in byedge.get(e, ()) for s in impose(S, idx)}))
    return forced, advance, feasible

def joint(F):
    f0, a0, t0 = prepare(F, False)
    f1, a1, t1 = prepare(transpose(F), True)
    goal = sum(m << (7 * i) for i, m in enumerate(F))
    seen = set()
    def visit(X, Y):
        if (X, Y) in seen:
            return None
        seen.add((X, Y))
        left = goal & ~(f0(X) | f1(Y))
        if not left:
            return X, Y
        best = None
        for e in bits(left):
            xs, ys = a0(X, e), a1(Y, e)
            if not xs and not ys:
                return None
            if best is None or len(xs) + len(ys) < len(best):
                best = [(x, Y) for x in xs] + [(X, y) for y in ys]
        for x, y in best:
            ans = visit(x, y)
            if ans is not None:
                return ans
        return None
    ans = visit(START, START)
    return ans, len(seen), t0.cache_info().misses + t1.cache_info().misses

t = time.monotonic()
stats, hist = Counter(), Counter()
passed = []
for F in forests():
    stats["forests"] += 1
    assert len(F) == 7 and sum(map(pc, F)) == 10
    T = transpose(F)
    if any(min(margins(M)) <= 0 or not flow(margins(M), START) for M in (F, T)):
        stats["initial rejection"] += 1
        continue
    n = pc(covered(projections(F)) | tr_edges(covered(projections(T))))
    hist[n] += 1
    if n < 10:
        stats["individual rejection"] += 1
    else:
        ans, nodes, calls = joint(F)
        stats["joint states"] += nodes
        stats["joint flow tests"] += calls
        stats["joint rejection" if ans is None else "joint pass"] += 1
        print("forest", F, "joint answer", ans, "states", nodes, "flows", calls, flush=True)
        if ans is not None:
            passed.append(F)
print("totals", dict(stats))
print("individual coverage histogram", sorted(hist.items()))
print("joint survivors", passed)
print("seconds", round(time.monotonic() - t, 2))
```
