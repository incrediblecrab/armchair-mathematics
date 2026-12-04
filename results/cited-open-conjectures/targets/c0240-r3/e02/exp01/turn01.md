```python
from collections import Counter
from math import gcd
from random import Random
from time import monotonic
from pysat.solvers import Minisat22

def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def rotate(mask, t, n):
    return ((mask << t) | (mask >> (n - t))) & ((1 << n) - 1)

def classes(n):
    full = (1 << n) - 1
    units = [a for a in range(1, n + 1) if gcd(a, n) == 1]
    seen = set()
    for b in range(full + 1):
        if b in seen or 2 * b.bit_count() > n:
            continue
        orbit = set()
        for a in units:
            image = sum(1 << ((a * i) % n) for i in positions(b))
            orbit.update(rotate(image, t, n) for t in range(n))
        orbit.update([full ^ x for x in orbit])
        assert seen.isdisjoint(orbit)
        seen.update(orbit)
        yield b, len(orbit)
    assert len(seen) == 1 << n

def rank(columns):
    pivots = {}
    for x in columns:
        while x:
            p = x.bit_length() - 1
            if p not in pivots:
                pivots[p] = x
                break
            x ^= pivots[p]
    return len(pivots)

def verify(n, b, cols):
    inside = list(positions(b))
    outside = list(positions(((1 << n) - 1) ^ b))
    dual = [0] * n
    for j, x in enumerate(outside):
        dual[x] = 1 << j
    for i, x in enumerate(inside):
        assert cols[x] == 1 << i
        dual[x] = sum(((cols[y] >> i) & 1) << j for j, y in enumerate(outside))
    for support, matrix in ((inside, cols), (outside, dual)):
        for t in range(n):
            assert rank(matrix[(i + t) % n] for i in support) == len(support)
    return dual

def search(n, b):
    inside = list(positions(b))
    k = len(inside)
    if k == 0:
        return "SAT", [0] * n
    outside = [i for i in range(n) if i not in inside]
    index = {x: j for j, x in enumerate(inside)}
    oi = {x: j for j, x in enumerate(outside)}
    shifts = sorted({rotate(b, t, n) for t in range(n)})
    blocks = [list(positions(s)) for s in shifts]
    cnf, cache = [], {}
    top = k * len(outside)

    def parity(x, u):
        nonlocal top
        lo = u & -u
        a = 1 + k * oi[x] + lo.bit_length() - 1
        if lo == u:
            return a
        if (x, u) not in cache:
            c = parity(x, u ^ lo)
            top += 1
            z = cache[x, u] = top
            cnf.extend(([a, c, -z], [-a, -c, -z], [a, -c, z], [-a, c, z]))
        return cache[x, u]

    fixed_masks = []
    for block in blocks:
        fixed = sum(1 << index[x] for x in block if x in index)
        fixed_masks.append(fixed)
        free = [x for x in block if x in oi]
        # Other u already have a dot product of 1 on an identity column.
        allowed_u = ((1 << k) - 1) ^ fixed
        u = allowed_u
        while u:
            cnf.append([parity(x, u) for x in free])
            u = (u - 1) & allowed_u

    with Minisat22(bootstrap_with=cnf) as solver:
        def finish():
            positive = set(v for v in solver.get_model() if v > 0)
            col = [0] * n
            for x, j in index.items():
                col[x] = 1 << j
            for x in outside:
                col[x] = sum(1 << j for j in range(k) if 1 + k * oi[x] + j in positive)
            return "SAT", col

        solver.conf_budget(180)
        result = solver.solve_limited()
        if result is True:
            return finish()
        if result is False:
            return "UNSAT", None

        # Give SAT partial assignments whose assigned columns are independent
        # on each shift. Failure under assumptions is never counted as UNSAT.
        rng = Random((n << 20) + b)
        base = [[v for v in range(1 << k) if not (v & ~m)] for m in fixed_masks]
        incident = {x: [j for j, q in enumerate(blocks) if x in q] for x in outside}
        for attempt in range(32):
            spans = [q.copy() for q in base]
            order = outside.copy()
            rng.shuffle(order)
            assumptions = []
            for x in order[:-1]:
                candidates = set(range(1, 1 << k))
                for j in incident[x]:
                    candidates.difference_update(spans[j])
                if not candidates:
                    break
                v = rng.choice(sorted(candidates))
                for j in incident[x]:
                    q = spans[j]
                    q.extend([w ^ v for w in q])
                for j in range(k):
                    lit = 1 + k * oi[x] + j
                    assumptions.append(lit if (v >> j) & 1 else -lit)
            else:
                solver.conf_budget(100)
                if solver.solve_limited(assumptions=assumptions) is True:
                    return finish()

        solver.conf_budget(4000)
        result = solver.solve_limited()
        if result is True:
            return finish()
        return ("UNSAT" if result is False else "UNKNOWN"), None

start = monotonic()
exceptions = []
sample = None
total = Counter()
for n in range(1, 17):
    count = Counter()
    certified_patterns = 0
    for b, orbit_size in classes(n):
        status, col = search(n, b) if monotonic() - start < 260 else ("NOT_RUN", None)
        count[status] += 1
        if status != "SAT":
            exceptions.append((n, hex(b), status))
            continue
        dual = verify(n, b, col)
        certified_patterns += orbit_size
        if n == 16 and b.bit_count() == 8 and len({rotate(b, t, n) for t in range(n)}) == n:
            sample = (n, list(positions(b)), col, dual)
    total.update(count)
    print("n", n, "paired affine classes", dict(count),
          "individual B certified", certified_patterns, "/", 1 << n, flush=True)
print("Totals:", dict(total))
print("Exceptions (bit i represents residue i):", exceptions)
print("Example (n, B, primal columns, dual columns), binary digits are row entries:", sample)
```
