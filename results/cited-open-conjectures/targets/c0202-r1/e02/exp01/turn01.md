```python
from pysat.solvers import Solver
from random import Random

n = 41
M = (1 << n) - 1

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    for d in (1, 2, 4, 8, 16, 32):
        x ^= x >> d
    return x

def rotations(x):
    for _ in range(n):
        yield x
        x = ((x << 1) & M) | (x >> (n - 1))

def first(x):
    return min(map(rank, rotations(x)))

def bits(x):
    return format(x, "041b")

# Symbolic B: b are its rank bits, x are its word bits. Require b <=
# the prefix-parity rank of every rotation. A will be specialized exactly.
clauses = []
nv = 0

def var():
    global nv
    nv += 1
    return nv

def xor(p, q):
    s = var()
    clauses.extend(([p, q, -s], [-p, -q, -s], [p, -q, s], [-p, q, s]))
    return s

b = [var() for _ in range(n)]
x = [b[0]] + [xor(b[j-1], b[j]) for j in range(1, n)]
clauses.extend((x[:], [-p for p in x]))
one = var()
clauses.append([one])

for k in range(1, n):
    w = x[k:] + x[:k]
    r = [w[0]]
    for p in w[1:]:
        r.append(xor(r[-1], p))
    active = one
    for j, (p, q) in enumerate(zip(b, r)):
        clauses.append([-active, -p, q])
        if j + 1 < n:
            nxt = var()
            clauses.extend(([-active, p, q, nxt], [-active, -p, -q, nxt]))
            active = nxt

solver = Solver(name="g4", bootstrap_with=clauses)

def prefix(t, length):
    return [v if t & (1 << (n-1-j)) else -v for j, v in enumerate(b[:length])]

# Smallest canonical rank in [lo, hi), or None. The dyadic blocks are
# disjoint and tested in increasing order; no rank in the interval is omitted.
def smallest(lo, hi):
    queries = 0
    while lo < hi:
        size = min(lo & -lo, 1 << ((hi-lo).bit_length()-1))
        p = prefix(lo, n - (size.bit_length()-1))
        queries += 1
        if solver.solve(assumptions=p):
            for v in b[len(p):]:
                p.append(-v if solver.solve(assumptions=p+[-v]) else v)
            t = sum(1 << (n-1-j) for j in range(n) if p[j] > 0)
            assert lo <= t < hi and first(gray(t)) == t
            return t, queries
        lo += size
    return None, queries

rng = Random(410037)
for _ in range(100):
    w = rng.randrange(1, M)
    for t in (rank(w), first(w)):
        assert solver.solve(assumptions=prefix(t, n)) == (first(gray(t)) == t)
assert all(not solver.solve(assumptions=prefix(rank(w), n)) for w in (0, M))

# Flipping LSB-indexed bit i toggles rank bits 0 through i. After k
# left rotations the toggled word bit is (i+k) mod n.
masks = [[(1 << ((i+k) % n + 1)) - 1 for k in range(n)] for i in range(n)]
seen = set()

def check(label, predecessors):
    tested = gaps = queries = 0
    largest = None
    for a in predecessors:
        if a in seen:
            continue
        seen.add(a)
        A = gray(a)
        rr = list(map(rank, rotations(A)))
        assert 0 < A < M and min(rr) == a
        neighbors = [min(v ^ m for v, m in zip(rr, row)) for row in masks]
        if tested == 0:
            assert neighbors == [first(A ^ (1 << i)) for i in range(n)]
        tested += 1
        # The requested 41 disjunctions reduce exactly to b < u when a
        # is fixed: u is the least neighbor first-rank strictly above a.
        u = min((v for v in neighbors if v > a), default=M+1)
        if u == a + 1:
            continue
        gaps += 1
        s, q = smallest(a+1, u)
        queries += q
        if A.bit_count() != n-1:
            record = (u-a-1, a, u)
            if largest is None or record > largest:
                largest = record
        if s is not None:
            S = gray(s)
            dist = min((A ^ v).bit_count() for v in rotations(S))
            assert dist > 1 and all(v <= a or v > s for v in neighbors)
            print("WITNESS", label, "A,S =", bits(A), bits(S), "a,s,u =", a,s,u)
            print("rotation ranks A =", rr)
            print("rotation ranks S =", list(map(rank, rotations(S))))
            print("neighbor first-ranks, flipped bit indexed from LSB =", neighbors)
            print("minimum rotational Hamming distance =", dist, flush=True)
            raise SystemExit
    print(label, "new A =", tested, "nonempty intervals =", gaps,
          "UNSAT dyadic blocks =", queries,
          "largest (interval size,a,u), excluding last necklace =", largest, flush=True)

# Since 41 is prime, there is no nonconstant exact short-root power.
# Repeat the root cyclically up to 41 bits, then flip exactly one bit.
# Enumerating every odd-weight root also includes every phase.
for k in range(1, 9):
    batch = set()
    for root in range(1 << k):
        if root.bit_count() % 2 == 0:
            continue
        pattern = format(root, f"0{k}b")
        base = int((pattern * ((n+k-1)//k))[:n], 2)
        for i in range(n):
            w = base ^ (1 << i)
            if 0 < w < M:
                batch.add(first(w))
    check(f"odd root length {k}", sorted(batch))

# An additional reproducible sample with no periodic-shape restriction.
rng = Random(41)
check("uniform nonconstant words, seed 41",
      [first(rng.randrange(1, M)) for _ in range(4096)])
print("distinct predecessors tested =", len(seen), flush=True)
solver.delete()
```
