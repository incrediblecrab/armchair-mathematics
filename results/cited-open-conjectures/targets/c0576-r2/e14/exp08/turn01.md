```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from math import factorial, prod
import numpy as np

# Bits 0..5 are p1..p6; bits 6..11 are q1..q6.
v = [1 << i for i in range(6)] + [63 ^ (1 << i) for i in range(6)]
E = 4095
def sub(A, B):
    return (A & B) == A

rank, closure = [], []
for S in range(E + 1):
    span = {0}
    for i, x in enumerate(v):
        if S >> i & 1 and x not in span:
            span |= {y ^ x for y in span}
    rank.append(len(span).bit_length() - 1)
    closure.append(sum(1 << i for i, x in enumerate(v) if x in span))

flats = sorted(set(closure))
level = [[F for F in flats if rank[F] == j] for j in range(7)]
P = closure[3]
marks = tuple(closure[P | (1 << i) | (1 << j)]
              for i, j in [(2, 3), (4, 5), (8, 10), (9, 11)])
hyp = level[5]
assert all(rank[F] == 4 and sub(P, F) for F in marks)
assert all(closure[F | G] == E for F, G in combinations(marks, 2))
def kind(H):
    return int(sub(P, H)), sum(sub(F, H) for F in marks)
print("flat counts:", list(map(len, level)), "P, marks:", P, marks)
print("hyperplane types (contains P, number of contained marks):", Counter(map(kind, hyp)))

# Leg permutations and even leg flips are spike automorphisms.
# Preserve P and the unordered four marks. Even a subgroup suffices
# for exhaustive orbit enumeration.
group = []
for p in permutations(range(2)):
    for q in permutations(range(2, 6)):
        perm = p + q
        for flip in range(0, 64, 4):
            if flip.bit_count() % 2:
                continue
            im = [1 << (perm[i % 6] + 6 * ((i // 6) ^ (flip >> (i % 6) & 1)))
                  for i in range(12)]
            def image(S):
                return sum(im[i] for i in range(12) if S >> i & 1)
            if {image(F) for F in marks} == set(marks):
                g = {H: image(H) for H in hyp}
                assert set(g.values()) == set(hyp)
                group.append(g)
print("stabilizer size:", len(group))

# Negative edits cannot be nef: on [0,H], singleton constraints
# make all masses nonnegative. The unchanged base height at H is
# already attained at 0, P, or its unique contained mark.
assert all(kind(H) in [(0, 0), (1, 0), (1, 1)] for H in hyp)
def canonical(row):
    return min(tuple(sorted((g[H], s) for H, s in row)) for g in group)
rows = Counter()
for H in hyp:
    for s in (1, 2):
        rows[canonical(((H, s),))] += 1
for H, K in combinations(hyp, 2):
    for s, u in product((1, 2), repeat=2):
        rows[canonical(((H, s), (K, u)))] += 1
print("nonnegative nonzero edits: labelled, orbits:", sum(rows.values()), len(rows))

# In simplicial coordinates h_S, D0+s*(-x_H) has coefficients
# (t,1,1,1,1,s,-s) at (P,F1,F2,F3,F4,H,E).
# Chow top mixed degrees and LLPP Euler characteristics of products
# of (1-L_S^-1) are the dragon Hall-Rado indicators. Every proper
# nonempty join of the listed flats is one of P,F1,...,F4,H.
def binom(n, k):
    return prod(range(n-k+1, n+1)) // factorial(k)
def one(H, s, t):
    S = (P,) + marks + (H, E)
    m = (t, 1, 1, 1, 1, s, -s)
    V = chi = 0
    for k in range(6):
        for seq in combinations_with_replacement(range(7), k):
            if any(sum(sub(S[i], B) for i in seq) >= rank[B] for B in S[:-1]):
                continue
            n = [seq.count(i) for i in range(7)]
            chi += (-1)**k * prod(binom(b, j) for b, j in zip(m, n))
            if k == 5:
                V += (120 // prod(factorial(j) for j in n)) * prod(b**j for b, j in zip(m, n))
    return V, -chi

# Distinct hyperplane divisors are disjoint, so both invariants have
# additive edit corrections, including in K-theory. h_P^2=0.
base = np.array([one(hyp[0], 0, t) for t in (0, 1)], dtype=np.int64)
delta = {}
print("control (V,Q) at t=0,1:", base.tolist())
for typ in sorted(set(map(kind, hyp))):
    H = next(H for H in hyp if kind(H) == typ)
    for s in (1, 2):
        d = np.array([one(H, s, t) for t in (0, 1)], dtype=np.int64) - base
        delta[typ, s] = d
        print("edit correction at t=0,1:", typ, s, d.tolist())

# Exact rank-gap-two projections, without treating these as sufficient.
intervals = [(A, B, [G for G in level[j+1] if sub(A, G) and sub(G, B)])
             for j in range(5) for A in level[j] for B in level[j+2] if sub(A, B)]
def cuts(z):
    return np.array([z(B) + (len(L)-1)*z(A) - sum(z(G) for G in L)
                     for A, B, L in intervals], dtype=np.int64)
b = cuts(lambda G: sum(sub(F, G) for F in marks))
p = cuts(lambda G: int(sub(P, G)))
assert min(b) >= 0 and set(p) <= {0, 1}
ed = {H: cuts(lambda G: int(G == H)) for H in hyp}
def impose(lo, hi, c, slope):  # integer t with c + slope*t >= 0
    if slope > 0:
        lo = max(lo, -(c // slope))
    elif slope < 0:
        q = c // (-slope)
        hi = q if hi is None else min(hi, q)
    elif c < 0:
        return 1, 0
    return lo, hi

status, weighted, windows = Counter(), Counter(), []
for row, weight in rows.items():
    C = b.copy()
    W = base.copy()
    for H, s in row:
        C += s * ed[H]
        W += delta[kind(H), s]
    if np.any(C[p == 0] < 0):
        key = "gap2 impossible"
    else:
        lo = max(0, int((-C[p == 1]).max()))
        v0, q0 = map(int, W[0])
        dv, dq = map(int, W[1] - W[0])
        l, h = impose(lo, None, v0-1, dv)
        l, h = impose(l, h, -q0-1, -dq)
        if h is not None and l > h:
            key = "gap2 feasible, no integral sign window"
        else:
            key = "gap2 and sign survive"
            windows.append((row, lo, (l, h), (v0, dv, q0, dq), weight))
    status[key] += 1
    weighted[key] += weight
print("gap2 intervals:", len(intervals), "orbit counts:", dict(status), "labelled:", dict(weighted))
print("survivor signatures:", Counter(tuple(sorted((kind(H), s) for H,s in w[0])) for w in windows))
print("first survivor orbits (masks, gap2 lower bound, sign window, V0,V',Q0,Q', orbit size):")
for w in windows[:12]:
    print(w)
```
