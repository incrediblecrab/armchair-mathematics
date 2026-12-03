```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np

# Check whether the exclusion can be certified without SAT: for a possible
# witness, test the graph containing *every* still-allowed arc. A separator
# in that graph rules out every completion below it.
start = monotonic()
V = range(15)
X = range(1, 8)
rho = [0, *range(8, 15), *X]
path = [1, 2, 3, 0, 4, 5, 6, 7]
paired = [(rho[i], j) for i, j in zip(path, path[1:])]
reps = paired + [(11, 4)]
H = reps + [(rho[v], rho[u]) for u, v in paired]
bits = [(i, j, 1 << (8*(i-1)+j)) for i in X for j in range(8) if i != j]
full = sum(bit for _, _, bit in bits)
cols = [5-sum(v == j for u, v in H) for j in range(8)]
supports = list(combinations(X, 3))
deletions = [sum(1 << v for v in S) for t in range(4) for S in combinations(V, t)]
allv = (1 << 15)-1
alive = allv ^ np.array(deletions, dtype=np.int32)
roots = alive & -alive

# Retain fixed-arc sole crossings for the eight representatives.
masks = np.arange(1 << 15, dtype=np.int32)
group = np.full(1 << 15, -1, dtype=np.int8)
for g in range(8):
    group[1 << g] = g
pieces = []
for S in deletions:
    if S.bit_count() != 3:
        continue
    a = masks[(masks & S) == 0]
    b = allv ^ S ^ a
    cross = np.zeros(len(a), dtype=np.int32)
    for h, (u, v) in enumerate(H):
        cross |= ((a >> u) & (b >> v) & 1) << h
    keep = group[cross] >= 0
    pieces.append((a[keep], b[keep], group[cross[keep]]))
a, b, g = (np.concatenate(q) for q in zip(*pieces))
del pieces
forbid = np.zeros((len(a), 7), dtype=np.uint8)
for i, j, bit in bits:
    crossed = ((a >> i) & (b >> j) | (a >> rho[j]) & (b >> rho[i])) & 1
    forbid[:, i-1] |= (crossed << j).astype(np.uint8)
pop = np.array([m.bit_count() for m in range(256)], dtype=np.int16)
keep = (pop[forbid] <= 4).all(axis=1)
a, b, g, forbid = (q[keep] for q in (a, b, g, forbid))
avail = np.zeros((len(a), 8), dtype=np.uint8)
for i, j, bit in bits:
    avail[:, j] |= (1 ^ ((forbid[:, i-1] >> j) & 1)) << (i-1)
keep = (pop[avail] >= cols).all(axis=1)
a, b, g, forbid, avail = (q[keep] for q in (a, b, g, forbid, avail))
packed = sum(forbid[:, i-1].astype(np.uint64) << (8*(i-1)) for i in X)
sm = [sum(1 << (i-1) for i in s) for s in supports]
feasible = np.ones((len(a), 35), dtype=bool)
for T in range(1, 128):
    cap = np.minimum(pop[avail & T], cols).sum(axis=1)
    feasible &= cap[:, None] >= [4*T.bit_count()-(m & T).bit_count() for m in sm]

def find_cut(out, inc):
    for rev, rows in enumerate((out, inc)):
        tables = []
        for lo, hi in ((0, 8), (8, 15)):
            t = np.zeros(1 << (hi-lo), dtype=np.int32)
            for v in range(lo, hi):
                n = 1 << (v-lo)
                t[n:2*n] = t[:n] | rows[v]
            tables.append(t)
        seen = roots
        while True:
            nxt = seen | ((tables[0][seen & 255] | tables[1][seen >> 8]) & alive)
            if np.array_equal(nxt, seen):
                break
            seen = nxt
        bad = np.flatnonzero(seen != alive)
        if len(bad):
            q = int(bad[0])
            L, R = int(seen[q]), int(alive[q] ^ seen[q])
            if rev:
                L, R = R, L
            assert L and R and not any((L >> u & 1) and (out[u] & R) for u in V)
            return L, deletions[q], R
    return None

totals, individual, strong, done = Counter(), Counter(), 0, 0
forced_nodes = 0

def run_case(s, F, opts):
    global strong, done, forced_nodes
    fixed = H + F
    lines = [(sum(t for u,v,t in bits if u == i), 4-(i in s)) for i in X]
    lines += [(sum(t for u,v,t in bits if v == j), cols[j]) for j in range(8)]

    @lru_cache(maxsize=8192)
    def obstruction(m):
        out, inc = [0]*15, [0]*15
        def arc(u, v):
            out[u] |= 1 << v
            inc[v] |= 1 << u
        for u, v in fixed:
            arc(u, v)
        for u, v, t in bits:
            if m & t:
                arc(u, v)
                arc(rho[v], rho[u])
        return find_cut(out, inc)

    def propagate(m, forced):
        while True:
            old = (m, forced)
            for line, d in lines:
                allowed, present = m & line, forced & line
                if allowed.bit_count() < d or present.bit_count() > d:
                    return None
                if allowed.bit_count() == d:
                    forced |= allowed
                elif present.bit_count() == d:
                    m &= ~(allowed ^ present)
            if (m, forced) == old:
                return old

    def search(m, forced):
        global forced_nodes
        if monotonic()-start > 275:
            raise TimeoutError
        forced_nodes += 1
        p = propagate(m, forced)
        if p is None:
            return None
        m, forced = p
        if obstruction(m) is not None:
            return None
        if m == forced:
            return m
        # Branch exhaustively on the line with the fewest legal fillings.
        choices = []
        for line, d in lines:
            free = (m ^ forced) & line
            if free:
                need = d-(forced & line).bit_count()
                choices.append((comb(free.bit_count(), need), free, need))
        _, free, need = min(choices)
        entries = [t for _, _, t in bits if t & free]
        for c in combinations(entries, need):
            take = sum(c)
            result = search((m & ~free) | take, forced | take)
            if result is not None:
                return result
        return None

    example = search(full, 0)
    if example is not None:
        assert all((example & line).bit_count() == d for line,d in lines)
        strong += 1
    individual[sum(bool(z) for z in opts)] += 1
    outcomes = {}
    for z in opts:
        for f in z:
            if f not in outcomes:
                m = full ^ f
                if obstruction(m) is not None:
                    outcome = "separator_before_propagation"
                else:
                    p = propagate(m, 0)
                    assert p is not None
                    if obstruction(p[0]) is not None:
                        outcome = "separator_after_propagation"
                    else:
                        ans = search(*p)
                        assert ans is None, (s, F, f, ans)
                        outcome = "excluded_after_branching"
                outcomes[f] = outcome
            totals[outcomes[f]] += 1
    done += 1
    obstruction.cache_clear()

try:
    for si, s in enumerate(supports):
        for swap in [(), *combinations(s, 2)]:
            pi = dict(zip(s, s))
            if swap:
                i, j = swap
                pi[i], pi[j] = j, i
            F = [(i, 7+pi[i]) for i in s]
            ok = feasible[:, si].copy()
            for u, v in F:
                ok &= ((a >> u) & (b >> v) & 1) == 0
            opts = [list(map(int, np.unique(packed[ok & (g == t)]))) for t in range(8)]
            run_case(s, F, opts)
except TimeoutError:
    print("Independent check reached its time limit; counts below are partial.")
print("Cases completed:", done, "cases with a verified strong completion:", strong)
print("Degree-feasible representative counts:", sorted(individual.items()))
print("Classification of (case, representative, distinct forbidden mask):", dict(totals))
print("Search nodes including baseline strong examples:", forced_nodes,
      "seconds:", round(monotonic()-start, 2))
```
