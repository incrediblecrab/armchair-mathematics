```python
from itertools import combinations
from collections import Counter
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# A matching key stores the partner of point i in nibble i.
edge = [[(b << (4*a)) | (a << (4*b)) for b in range(16)] for a in range(16)]
def matchings(mask, key):
    if not mask:
        yield key
        return
    bit = mask & -mask
    a = bit.bit_length() - 1
    rest = mask ^ bit
    choices = rest
    while choices:
        bit = choices & -choices
        b = bit.bit_length() - 1
        yield from matchings(rest ^ bit, key | edge[a][b])
        choices ^= bit

N = 2027025
keys = np.fromiter(matchings(65535, 0), dtype=np.uint64, count=N)
keys.sort()
assert np.all(keys[:-1] < keys[1:])

bases = []
for a in range(1, 16):
    for b in range(1, 16):
        if b == a:
            continue
        plane = (0, a, b, a ^ b)
        for c in range(1, 16):
            if c in plane:
                continue
            space = plane + tuple(x ^ c for x in plane)
            for d in range(1, 16):
                if d not in space:
                    bases.append(space + tuple(x ^ d for x in space))
assert len(bases) == 20160
lin = np.asarray(bases, dtype=np.uint8).T
G = np.ascontiguousarray(
    (lin[:, :, None] ^ np.arange(16, dtype=np.uint8)).reshape(16, -1))
del bases, lin
assert G.shape == (16, 322560)
etable = np.asarray(edge, dtype=np.uint64)

def pairs(k):
    return [(a, (k >> (4*a)) & 15) for a in range(16) if a < ((k >> (4*a)) & 15)]

owner = np.full(N, -1, dtype=np.int16)
reps, sizes = [], []
start = 0
while start < N:
    if owner[start] != -1:
        start += 1
        continue
    k = int(keys[start])
    images = np.zeros(G.shape[1], dtype=np.uint64)
    for a, b in pairs(k):
        images |= etable[G[a], G[b]]
    u = np.unique(images)
    ix = np.searchsorted(keys, u)
    assert np.array_equal(keys[ix], u) and np.all(owner[ix] == -1)
    owner[ix] = len(reps)
    reps.append(k)
    sizes.append(len(ix))
    start += 1

r = len(reps)
A = np.zeros((r, r), dtype=np.int64)
for i, k in enumerate(reps):
    switches = []
    for (a,b), (c,d) in combinations(pairs(k), 2):
        unchanged = k ^ edge[a][b] ^ edge[c][d]
        switches.extend((unchanged | edge[a][c] | edge[b][d],
                         unchanged | edge[a][d] | edge[b][c]))
    assert len(set(switches)) == 56
    v = np.asarray(switches, dtype=np.uint64)
    ix = np.searchsorted(keys, v)
    assert np.array_equal(keys[ix], v)
    A[i] = np.bincount(owner[ix], minlength=r)
flows = np.asarray(sizes)[:, None] * A
assert np.array_equal(flows, flows.T) and np.all(A.sum(axis=1) == 56)
print("orbits", r, "total", sum(sizes), "orbit-size histogram", sorted(Counter(sizes).items()))

# Exact row equations: 4*x_i + sum_j A_ij*x_j = 4.
Q = A + 4*np.eye(r, dtype=np.int64)
pool = IDPool(start_from=r+1)
guards = [pool.id(("row", i)) for i in range(r)]
with Solver(name="g4") as s:
    for i, row in enumerate(Q):
        lits = []
        for j, c in enumerate(row):
            if c > 4:
                s.add_clause([-guards[i], -(j+1)])
            else:
                lits.extend([j+1]*int(c))
        clauses = (CardEnc.equals(lits=lits, bound=4, vpool=pool,
                                  encoding=EncType.seqcounter).clauses
                   if len(lits) >= 4 else [[]])
        for clause in clauses:
            s.add_clause([-guards[i]] + clause)
    if not s.solve(assumptions=guards):
        core = list(s.get_core())
        for h in core.copy():
            trial = [v for v in core if v != h]
            if not s.solve(assumptions=trial):
                core = trial
        rows = sorted(guards.index(h) for h in core)
        used = sorted({int(j) for i in rows for j in np.flatnonzero(Q[i])})
        print("UNSAT; deletion-minimal core rows", rows)
        for i in rows:
            print("Q row", i, [(int(j), int(Q[i,j])) for j in np.flatnonzero(Q[i])])
        for j in used:
            print("orbit", j, "size", sizes[j], "partner nibbles 0..15",
                  "".join(format((reps[j] >> (4*a)) & 15, "x") for a in range(16)))
    else:
        count = 0
        while count < 10:
            model = set(s.get_model())
            x = np.array([int(j+1 in model) for j in range(r)])
            assert np.all(Q @ x == 4) and int(x @ sizes) == 135135
            print("active orbit representatives (partner nibbles 0..15):",
                  [("".join(format((reps[j] >> (4*a)) & 15, "x") for a in range(16)),
                    sizes[j]) for j in np.flatnonzero(x)])
            count += 1
            s.add_clause([-(j+1) if x[j] else j+1 for j in range(r)])
            if not s.solve(assumptions=guards):
                print("exhausted all", count, "matching solutions")
                break
        else:
            print("at least 11 matching solutions; no phases tested yet")
```
