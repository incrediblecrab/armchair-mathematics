```python
from functools import lru_cache
from threading import Timer
from time import monotonic
import numpy as np
from pysat.solvers import Minisat22

class Circuit:
    def __init__(self):
        self.nv = 1
        self.cl = [[1]]  # literal 1 is true
        self.cache = {}

    def new(self):
        self.nv += 1
        return self.nv

    def gate(self, key, clauses):
        if key not in self.cache:
            r = self.new()
            self.cl.extend(clauses(r))
            self.cache[key] = r
        return self.cache[key]

    def xor(self, a, b):
        if a < 0: return -self.xor(-a, b)
        if b < 0: return -self.xor(a, -b)
        if a == b: return -1
        if a == 1: return -b
        if b == 1: return -a
        a, b = sorted((a, b))
        return self.gate(('x', a, b), lambda r: [
            [-a, -b, -r], [a, b, -r], [a, -b, r], [-a, b, r]])

    def both(self, a, b):
        if a == -1 or b == -1 or a == -b: return -1
        if a == 1 or a == b: return b
        if b == 1: return a
        a, b = sorted((a, b))
        return self.gate(('a', a, b), lambda r: [
            [-r, a], [-r, b], [r, -a, -b]])

    def mux(self, s, t, f):
        if s < 0: return self.mux(-s, f, t)
        if s == 1 or t == f: return t
        if t == 1: return -self.both(-s, -f)
        if f == 1: return -self.both(s, -t)
        if t == -1: return self.both(-s, f)
        if f == -1: return self.both(s, t)
        if t == -f: return self.xor(s, f)
        return self.gate(('m', s, t, f), lambda r: [
            [-s, -t, r], [-s, t, -r], [s, -f, r], [s, f, -r]])

    def cmp(self, a, b, strict=False):
        r = -1 if strict else 1
        for p, q in zip(reversed(a), reversed(b)):
            r = self.mux(-self.xor(p, q), r, q)
        return r

def instance(n, primitive):
    c = Circuit()

    def word():
        # A nonconstant minimum starts at the beginning of a longest zero run.
        return [-1] + [c.new() for _ in range(n - 2)] + [1]

    def rotation_ranks(z):
        rows = []
        for k in range(n):
            row, p = [], -1
            for b in z[k:] + z[:k]:
                p = c.xor(p, b)
                row.append(p)
            rows.append(row)
        return rows

    x, y = word(), word()
    X, Y = rotation_ranks(x), rotation_ranks(y)
    u, v = X[0], Y[0]
    for r in X[1:]:
        c.cl.append([c.cmp(u, r, strict=primitive)])
    for r in Y[1:]:
        c.cl.append([c.cmp(v, r)])
    c.cl.append([c.cmp(u, v, strict=True)])

    # A redundant consequence useful for propagation: even the displayed
    # representatives cannot differ in just one bit.
    dif = [c.xor(a, b) for a, b in zip(x, y)]
    for i in range(n):
        c.cl.append(dif[:i] + dif[i+1:])

    low, atmost_v = [[] for _ in x], [[] for _ in x]
    for k, r in enumerate(X):
        for bound, dest, is_u in ((u, low, True), (v, atmost_v, False)):
            eq = [-c.xor(a, b) for a, b in zip(r, bound)]
            flipped = [1] * (n + 1)
            for j in reversed(range(n)):
                # Is the complemented rank suffix <= the bound suffix?
                flipped[j] = c.mux(eq[j], bound[j], flipped[j+1])
            ordinary = None if is_u else c.cmp(r, bound)
            prefix_equal = 1
            for j in range(n):
                # Flipping word bit j complements precisely rank bits j..n-1.
                # If r and u differ before j, then r>u by minimality.
                if is_u:
                    test = c.both(prefix_equal, flipped[j])
                else:
                    test = c.mux(prefix_equal, flipped[j], ordinary)
                dest[(k+j) % n].append(test)
                prefix_equal = c.both(prefix_equal, eq[j])

    for L, H in zip(low, atmost_v):
        early = c.new()
        c.cl.append([-early] + L)
        c.cl.extend([early, -h] for h in H)
    return c, x, u, v

def gray(t):
    return t ^ (t >> 1)

def rank(z):
    r = 0
    while z:
        r ^= z
        z >>= 1
    return r

def rotations(n, z):
    mask = (1 << n) - 1
    return [((z << k) & mask) | (z >> (n-k)) for k in range(n)]

def minimum(n, z):
    return min(map(rank, rotations(n, z)))

@lru_cache(None)
def C(n, t):
    if t <= 0: return (1 << n) - 2
    if t >= 1 << n: return 0
    z = format(gray(t), f'0{n}b')
    tb = format(t, f'0{n}b')
    # A rotation is below t precisely when it starts with one of these.
    forbidden = [z[:j] + str(1-int(z[j])) for j in range(n) if tb[j] == '1']
    states = [z[:j] for j in range(n)]
    M = np.zeros((n, n), dtype=object)
    for i, p in enumerate(states):
        for b in '01':
            s = p + b
            if any(s.endswith(f) for f in forbidden):
                continue
            j = next(j for j in reversed(range(n)) if s.endswith(states[j]))
            M[i, j] += 1
    # After n symbols the suffix state is uniquely determined, so the trace
    # counts indexed cyclic words, not rotation classes.
    count = int(np.trace(np.linalg.matrix_power(M, n)))
    return count - int(rank((1 << n)-1) >= t)  # 0^n already fails t>0

def certificate(n, u, v, primitive):
    x = gray(u)
    assert 0 < u < v and minimum(n, x) == u and minimum(n, gray(v)) == v
    period = len(set(rotations(n, x)))
    assert not primitive or period == n
    neighbors = [minimum(n, x ^ (1 << i)) for i in range(n)]
    assert not any(u < a <= v for a in neighbors)
    count = C(n, u+1)
    assert count > C(n, v+1)
    lo, hi = u+1, v
    while lo < hi:
        mid = (lo+hi)//2
        if C(n, mid+1) < count: hi = mid
        else: lo = mid+1
    w = lo
    y = gray(w)
    d = min((x ^ a).bit_count() for a in rotations(n, y))
    assert minimum(n, y) == w and C(n, w) == count > C(n, w+1) and d > 1
    print("CERT", dict(n=n, u=u, v=v, w=w, x=format(x, f'0{n}b'),
          successor=format(y, f'0{n}b'), period=period,
          rotation_minima=(minimum(n, x), minimum(n, y)),
          C_u1=count, C_w=C(n, w), C_w1=C(n, w+1),
          neighbor_minima_LSB_first=neighbors, distance=d), flush=True)
    if n == 9:
        mins = [minimum(n, a) for a in range(1, (1 << n)-1)]
        assert all(C(n, t) == sum(a >= t for a in mins) for t in (u+1, w, w+1))

def pins(lits, value):
    return [b if value >> i & 1 else -b for i, b in enumerate(reversed(lits))]

def query(s, assumptions, seconds):
    timer = Timer(seconds, s.interrupt)
    timer.start()
    try:
        return s.solve_limited(assumptions=assumptions, expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

def value(lits, model):
    return int(''.join('1' if b in model else '0' for b in lits), 2)

def run(n, primitive):
    c, x, u, v = instance(n, primitive)
    print("CNF", n, primitive, c.nv, len(c.cl), flush=True)
    with Minisat22(bootstrap_with=c.cl) as s:
        if n == 9:
            jobs = [('fixed-113-146', pins(u, 113)+pins(v, 146), 5)]
            if primitive:
                jobs.append(('unrestricted', [], 10))
        else:
            jobs = [('unrestricted', [], 28)]
            jobs += [(f'u<2^{m}', [-b for b in u[:-m]], sec)
                     for m, sec in ((8, 3), (15, 5), (21, 7))]
            jobs += [(f'x starts 0 then {h} ones', x[1:1+h], 6)
                     for h in (n-12, n-20)]
        for label, assumptions, seconds in jobs:
            start = monotonic()
            ans = query(s, assumptions, seconds)
            print("RESULT", n, primitive, label,
                  {True:'SAT', False:'UNSAT', None:'UNKNOWN'}[ans],
                  round(monotonic()-start, 2), flush=True)
            if n == 9 and label.startswith("fixed"):
                assert ans is (not primitive)
            if ans is True:
                model = set(s.get_model())
                certificate(n, value(u, model), value(v, model), primitive)
                if primitive: return True
            if not assumptions and ans is False: break
    return False

run(9, False)
assert not run(9, True)
for n in (38, 39, 40, 41):
    if run(n, True): break
```
