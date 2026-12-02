```python
from collections import Counter
from functools import cache
import numpy as np
from pysat.solvers import Glucose4

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    for k in (1, 2, 4, 8, 16, 32):
        x ^= x >> k
    return x

def bits(x, n):
    return format(x, f"0{n}b")

def rotations(x, n):
    mask = (1 << n) - 1
    for _ in range(n):
        yield x
        x = ((x << 1) & mask) | (x >> (n - 1))

def canonical(x, n):
    return min(map(rank, rotations(x, n)))

def distance(x, y, n):
    return min((x ^ z).bit_count() for z in rotations(y, n))

def neighbor_bound(r, n):
    x, limit = gray(r), 1 << n
    ranks = (canonical(y, n) for j in range(n)
             if (y := x ^ (1 << j)) not in (0, limit - 1))
    return min((s for s in ranks if s > r), default=limit)

# Each pattern describes a first differing rank bit. The preceding Gray
# bits agree with gray(t), and the last Gray bit is the opposite one.
def forbidden(t, n, below):
    y = bits(gray(t), n)
    return [y[:i] + str(1 - int(y[i])) for i, d in enumerate(bits(t, n))
            if d == ("1" if below else "0")]

# Return a canonical model rank in (r,b), or None for UNSAT.
def ask(n, r, b):
    lo, hi = r + 1, b - 1
    variables = list(range(1, n + 1))
    clauses = [variables, [-j for j in variables]]
    if lo > hi:
        clauses.append([])
    else:
        for t, below, starts in ((lo, True, range(n)), (hi, False, (0,))):
            for p in forbidden(t, n, below):
                for start in starts:
                    clauses.append([(1 if c == "0" else -1) *
                                    (1 + (start + k) % n) for k, c in enumerate(p)])
        # The unrotated rank is also >= lo, so its common prefix is fixed.
        common = n - (lo ^ hi).bit_length()
        for i, c in enumerate(bits(gray(lo), n)[:common], 1):
            clauses.append([i if c == "1" else -i])
    with Glucose4(bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        ones = set(solver.get_model())
    z = int("".join("1" if j in ones else "0" for j in variables), 2)
    s = canonical(z, n)
    assert 0 < z < (1 << n) - 1 and r < s <= rank(z) < b
    return s

# Independent integer certificate: count indexed nonconstant words whose
# every rotation has rank >= t, by counting closed walks of length n.
@cache
def count(n, t):
    if t == 1 << n:
        return 0
    bad = tuple(forbidden(t, n, True))
    states = sorted({""} | {p[:i] for p in bad for i in range(1, len(p))},
                    key=lambda s: (len(s), s))
    index = {s: i for i, s in enumerate(states)}
    A = np.zeros((len(states), len(states)), dtype=np.int64)
    for i, s in enumerate(states):
        for c in "01":
            u = s + c
            if u.endswith(bad):
                continue
            while u not in index:
                u = u[1:]
            A[i, index[u]] += 1
    # n <= 61: every entry counts at most 2^n labeled walks from one state.
    total = sum(map(int, np.linalg.matrix_power(A, n).diagonal()))
    return total - int(t == 0) - int(rank((1 << n) - 1) >= t)

bases = {}
for n in (9, 15):
    seen, order = set(), []
    for x in range(1, (1 << n) - 1):
        if x not in seen:
            orbit = set(rotations(x, n))
            seen.update(orbit)
            order.append((min(map(rank, orbit)), len(orbit)))
    order.sort()
    bases[n] = []
    print("BASE n, necklaces:", n, len(order))
    for (r, period), (v, _) in zip(order, order[1:]):
        d = distance(gray(r), gray(v), n)
        if d == 1:
            continue
        b = neighbor_bound(r, n)
        expected = sum(p for s, p in order if s > r)
        assert count(n, r + 1) == count(n, v) == expected
        assert ask(n, r, v) is None and ask(n, r, b) is not None
        bases[n].append(bits(gray(r), n))
        print("base pair: words, ranks, period, rotation-distance, C(r+1)=C(v):",
              bits(gray(r), n), bits(gray(v), n), r, v, period, d, expected)

for n, m, copies in ((53, 9, 6), (59, 15, 4), (61, 15, 4)):
    seeds, raw = {}, 0
    for root in bases[m]:
        w = root * copies
        edits = ((i, "-", w[:i] + w[i+1:]) for i in range(len(w))) if n < len(w) else (
            (i, c, w[:i] + c + w[i:]) for i in range(len(w) + 1) for c in "01")
        for i, edit, u in edits:
            raw += 1
            r = canonical(int(u, 2), n)
            assert len(u) == n and 0 < gray(r) < (1 << n) - 1
            seeds.setdefault(r, (root, i, edit))
    print("PRIME n, raw edits, distinct necklaces:", n, raw, len(seeds), flush=True)
    stats, largest = Counter(), None
    for r, source in sorted(seeds.items()):
        b = neighbor_bound(r, n)
        model = ask(n, r, b)
        cr, cb = count(n, r + 1), count(n, b)
        assert cr >= cb and (model is not None) == (cr > cb)
        if model is None:
            v = b
        else:
            lo, hi = r + 1, model
            while lo < hi:
                mid = (lo + hi) // 2
                s = ask(n, r, mid + 1)
                if s is None:
                    lo = mid + 1
                else:
                    hi = s
            v = lo
            assert ask(n, r, v) is None
        if v == 1 << n:
            assert cr == 0
            stats["last necklace"] += 1
            continue
        assert canonical(gray(v), n) == v and cr == count(n, v)
        d = distance(gray(r), gray(v), n)
        displayed = (gray(r) ^ gray(v)).bit_count()
        assert (d > 1) == (model is not None)
        stats[(d, displayed)] += 1
        row = (v-r-1, r, v, b, d, displayed, cr, cb, source)
        largest = row if largest is None or row[0] > largest[0] else largest
        if d > 1 or displayed > 1:
            print("WITNESS: n, first-occurrence words, "
                  "(skipped ranks,r,v,b,rotation distance,displayed distance,"
                  "C(r+1)=C(v),C(b),source with zero-based edit):",
                  n, bits(gray(r), n), bits(gray(v), n), row, flush=True)
    print("successor counts by (rotation distance, displayed distance):", dict(stats))
    print("largest-gap row:", largest, flush=True)
```
