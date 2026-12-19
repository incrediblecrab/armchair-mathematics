```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
import numpy as np

ALL = 65535
S, T = 0x007f, 0x3f83
z = np.arange(65536, dtype=np.int32)
pc = np.array([x.bit_count() for x in range(65536)], dtype=np.int16)
U = np.ones(65536, dtype=bool)
for s in (S, T):
    U &= (pc[z & s] >= 2) & (pc[ALL ^ (z | s)] >= 2)
moves = []
for i, j in combinations(range(16), 2):
    a = z[((z & (1 << i)) == 0) & ((z & (1 << j)) != 0)]
    moves.append((a, a ^ ((1 << i) | (1 << j))))
passes = 0
while True:
    changed = False
    for a, b in moves:
        hit = U[a] & ~U[b]
        if hit.any():
            U[a[hit]], U[b[hit]] = False, True
            changed = True
    if not changed:
        break
    passes += 1
assert all(not (U[a] & ~U[b]).any() for a, b in moves)

def typ(x):
    return 2 - (x & 3).bit_count(), (x >> 2) & 4095, (x >> 14).bit_count()

def rep(v):
    u, w, c = v
    return (1 << (2-u)) - 1 | (w << 2) | (((1 << c)-1) << 14)

def earlier(x, y):
    if x.bit_count() != y.bit_count():
        return False
    while y:
        if (x & -x) > (y & -y):
            return False
        x &= x-1
        y &= y-1
    return True

def first_bits(x, k):
    out = 0
    for _ in range(k):
        assert x
        out |= x & -x
        x &= x-1
    return out

# Independent auditor: produce an ACTUAL set b earlier than y that
# conflicts with x. No prefix-excess or type adjacency test is used here.
@lru_cache(None)
def partner(x, r):
    limit = max(1, x.bit_count() + r - 15)
    pool = (ALL ^ x) | first_bits(x, limit)
    if pool.bit_count() < r:
        return -1
    b = first_bits(pool, r)
    assert b.bit_count() == r
    assert (x & b).bit_count() < 2 or (ALL ^ (x | b)).bit_count() < 2
    return b

def literal_conflict(x, y):
    b = partner(x, y.bit_count())
    return b >= 0 and earlier(b, y)

W = Counter()
for m in z[U]:
    x = int(m)
    v = typ(x)
    assert U[rep(v)] and earlier(rep(v), x)
    W[v] += 1
V = [v for v in sorted(W) if not literal_conflict(rep(v), rep(v))]

def packed(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

def matrix(vs):
    x = np.array([rep(v) for v in vs], dtype=np.int32)
    adj = [0] * len(vs)
    for k in range(2, 15):
        p = pc[x & ((1 << k)-1)]
        t = pc[x]-p
        one = [packed(p >= k+2-s) for s in range(k+1)]
        zero = [packed(t <= 14-k-h) for h in range(17-k)]
        for i, (s, h) in enumerate(zip(p.tolist(), t.tolist())):
            adj[i] |= one[s] & zero[h]
    return adj

R = matrix(V)
order = sorted(range(len(V)), key=lambda j: (-R[j].bit_count(), -W[V[j]], V[j]))
V = [V[j] for j in order]
R = matrix(V)
x = [rep(v) for v in V]
ids = {v: i for i,v in enumerate(V)}
wt = [W[v] for v in V]
full = (1 << len(V))-1
bad = [full ^ row for row in R]
assert all((R[j] >> j) & 1 for j in range(len(V)))

def bits(A):
    while A:
        bit = A & -A
        yield bit.bit_length()-1
        A ^= bit

ranks = (2,14,3,13,4,12,5,11,6,10,7,9,8)
outside = dict.fromkeys(ranks, 0)
gates = {}
for r in ranks:
    p = min(8, r, max(5, r-3)-1)
    g = ((1 << p)-1) | (((1 << (r-p))-1) << 8)
    gates[r] = ids[typ(g)]
    assert x[gates[r]] == g
for j,y in enumerate(x):
    r = y.bit_count()
    if (y & 255).bit_count() < max(5, r-3):
        assert earlier(x[gates[r]], y)
        outside[r] |= 1 << j

gate_checks = 0
def force(A, r):
    global gate_checks
    g = gates[r]
    for j in bits(A & bad[g]):
        assert literal_conflict(x[g], x[j])
        gate_checks += 1
    return A & R[g]

def audit_cover(A, emit=None):
    original = A
    rem = wt.copy()
    cost = charges = pair_checks = 0
    while A:
        B = A
        C = []
        while B:
            i = (B & -B).bit_length()-1
            C.append(i)
            B &= bad[i]
        for i,j in combinations(C, 2):
            assert literal_conflict(x[i], x[j])
            pair_checks += 1
        d = min(rem[i] for i in C)
        assert d > 0
        if emit is not None:
            emit(d, [V[i] for i in C])
        for i in C:
            rem[i] -= d
            if rem[i] == 0:
                A ^= 1 << i
        cost += d
        charges += 1
    assert all(rem[i] == 0 for i in bits(original))
    return cost, charges, pair_checks

A = full
leaves = {}
for r in ranks:
    assert A & (1 << gates[r])
    B = force(A, r)
    if r == 7:
        leaves["7,+9"] = audit_cover(force(B, 9))
        leaves["7,-9"] = audit_cover(B & ~outside[9])
    else:
        leaves[str(r)] = audit_cover(B)
    A &= ~outside[r]
assert all((x[i] & 255).bit_count() >= 5 and (x[i] >> 8).bit_count() <= 3
           for i in bits(A))
assert max(t[0] for t in leaves.values()) == 8546
print("shift passes / envelope size / eligible types / eligible weight:",
      passes, int(U.sum()), len(V), sum(wt))
print("first outsider: (upper bound, integer charges, literal conflict checks)")
for k, v in leaves.items():
    print(k, v)
print("totals: gate deletions audited / charges / within-clique pairs audited:",
      gate_checks, sum(v[1] for v in leaves.values()), sum(v[2] for v in leaves.values()))

# Independent literal check that no balanced product on any ordering can
# contain these seeds. Also verify the 104 deletions in the lower witness.
def in_product(m, X):
    return (m & X).bit_count() >= 5 and (m & (ALL ^ X)).bit_count() <= 3

balanced = [int(m) for m in z[pc == 8]]
common = sum(in_product(S,X) and in_product(T,X) for X in balanced)
X = 0x078f
P = [m for m in range(65536) if in_product(m, X)]
deleted = [m for m in P if (m&S).bit_count() < 2 or (ALL^(m|S)).bit_count() < 2]
assert T in P and S not in P and common == 0
assert all((m&S).bit_count() == 1 and (ALL^(m|S)).bit_count() >= 2 for m in deleted)
print("balanced splits checked / containing both seeds / witness size:",
      len(balanced), common, len(P)-len(deleted)+1)
```
