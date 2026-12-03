```python
from itertools import combinations
from collections import Counter
from math import prod
import numpy as np

I = np.eye(7, dtype=np.int64)
A = 2 * I
for i, j in [(0, 2), (2, 4), (1, 3), (3, 4), (4, 5), (5, 6)]:
    A[i, j] = A[j, i] = -1
S = [I - np.outer(I[i], A[i]) for i in range(7)]
rho = np.ones(7, dtype=np.int64)
J, K = (1, 3, 4, 6), (2, 3, 4)
x = tuple(map(int, "345613456134131"))
B = tuple(map(int, "45624534132456245341324513426134131"))
digits = lambda w: "".join(map(str, w))

def matrix(w):
    m = I.copy()
    for i in w:
        m = m @ S[i]
    return m

# p_j = <rho, w alpha_j>. Its negative entries are the right descents.
def demazure(w):
    p, red = rho.copy(), []
    for i in w:
        if p[i] > 0:
            p = p - p[i] * A[i]
            red.append(i)
    return tuple(red), tuple(p)

def reduce_p(p):
    p, peeled = np.array(p), []
    while np.any(p < 0):
        i = int(np.flatnonzero(p < 0)[0])
        p = p - p[i] * A[i]
        peeled.append(i)
    assert np.array_equal(p, rho)
    return tuple(reversed(peeled))

def longest(gens):
    p, w = rho.copy(), []
    while any(p[i] > 0 for i in gens):
        i = next(i for i in gens if p[i] > 0)
        p = p - p[i] * A[i]
        w.append(i)
    return tuple(w)

def below(rows, word):
    p = np.atleast_2d(rows).copy()
    for i in reversed(word):
        p -= np.minimum(p[:, i:i+1], 0) * A[i]
    return (p == rho).all(axis=1)

aK, aJ = longest(K), longest(J)
X, MB = matrix(x), matrix(B)
assert len(demazure(x)[0]) == len(x) == 15
assert len(demazure(B)[0]) == len(B) == 35
assert np.all((rho @ X)[list(J)] < 0) and below(rho @ X, B)[0]

# Record both readings if the inserted expression is not reduced:
# D = Demazure-evaluate every letter; G = evaluate B' in the group first.
tops, samples = {}, {"D": {}, "G": {}}
for n in (1, 2):
    for gaps in combinations(range(1, len(B)), n):
        b = tuple(c for i, d in enumerate(B, 1)
                  for c in ((d, 0) if i in gaps else (d,)))
        group_b = reduce_p(rho @ matrix(b))
        for mode, middle in (("D", b), ("G", group_b)):
            word, key = demazure(aK + middle + aJ)
            tops.setdefault(key, word)
            samples[mode].setdefault(key, gaps)

L = max(map(len, tops.values()))
# Conjugation BFS on real roots, up to reflection length 2L.
# A nonsimple reflection admits a simple conjugation lowering length by 2.
front = {tuple(v) for v in I}
distance = dict.fromkeys(front, 0)
for k in range(1, L):
    nxt = set()
    for v in front:
        h = np.array(v)
        for i, c in enumerate(A @ h):
            u = h.copy()
            u[i] -= c
            if u[i] >= 0 and tuple(u) not in distance:
                nxt.add(tuple(u))
    distance.update(dict.fromkeys(nxt, k))
    front = nxt
roots = np.array(sorted(distance))
H = roots @ A
T_rho = rho - roots.sum(axis=1)[:, None] * H
tlen = np.array([2 * distance[tuple(v)] + 1 for v in roots])
assert all(len(reduce_p(p)) == l for p, l in zip(T_rho, tlen))
TX = T_rho @ X
up = roots @ (rho @ matrix(x[::-1])) > 0
eligible = (TX[:, list(J)] < 0).all(axis=1)
old = below(TX, B)
assert old.sum() == 35
oldroot = np.array([0, 0, 1, 1, 1, 0, 0])
oldi = int(np.flatnonzero((roots == oldroot).all(axis=1))[0])

def reflected(m, r):
    return m - np.outer(roots[r], H[r] @ m)

def degree(m, w):
    rows = (T_rho @ m)[tlen <= 2 * len(w)]
    return int(below(rows, w).sum())

assert degree(reflected(X, oldi), B) == 36
print("w0(K), w0(J):", digits(aK), digits(aJ))
print("raw insertions:", len(B)-1, (len(B)-1)*(len(B)-2)//2,
      "distinct D/G/common:", len(samples["D"]), len(samples["G"]),
      len(samples["D"].keys() & samples["G"].keys()),
      "max length, labels:", L, len(roots), flush=True)

# Fallback when no upward neighbor witnesses positivity. Enumerate the
# whole quotient ideal on a weight whose stabilizer is exactly W_J.
lam = np.array([int(i not in J) for i in range(7)])
def point(w):
    p = lam.copy()
    for i in reversed(w):
        p -= p[i] * A[i]
    return p

def upper_scan(w):
    P = lam[None, :].copy()
    for i in reversed(w):
        Q = P[P[:, i] > 0]
        if len(Q):
            P = np.unique(np.concatenate((P, Q-Q[:, i:i+1]*A[i])), axis=0)

    # Strip a reduced word for each coset minimum on the left, testing
    # x^J <= v^J by the same greedy Bruhat recurrence.
    V = P.copy()
    U = np.tile(point(x), (len(P), 1))
    while np.any(V < 0):
        for i in range(7):
            take = V[:, i] < 0
            U -= (take * np.minimum(U[:, i], 0))[:, None] * A[i]
            V -= np.minimum(V[:, i:i+1], 0) * A[i]
    assert (V == lam).all()
    Z = P[(U == lam).all(axis=1)]
    lo, hi = P.min(axis=0), P.max(axis=0)
    widths = hi - lo + 1
    cap = prod(map(int, widths))
    assert cap < 2**63-1

    def encode(Q):
        k = np.zeros(len(Q), dtype=np.int64)
        for i in range(7):
            k = k * widths[i] + (Q[:, i] - lo[i])
        return k

    keys = np.append(np.sort(encode(P)), np.int64(cap))
    deg = np.zeros(len(Z), dtype=int)
    for r in np.flatnonzero(tlen <= 2 * len(w)):
        Q = Z - np.outer(Z @ roots[r], H[r])
        keep = ((lo <= Q) & (Q <= hi)).all(axis=1)
        k = encode(Q[keep])
        deg[keep] += keys[np.searchsorted(keys, k)] == k
    assert deg.min() == len(w)
    pos = np.flatnonzero(deg > len(w))
    witness = None
    if len(pos):
        p, minimal = Z[pos[0]].copy(), []
        while np.any(p < 0):
            i = int(np.flatnonzero(p < 0)[0])
            p -= p[i] * A[i]
            minimal.append(i)
        z = tuple(minimal) + aJ
        assert below(rho @ X, z)[0] and below(rho @ matrix(z), w)[0]
        dz = degree(matrix(z), w)
        assert dz == deg[pos[0]]
        witness = (digits(z), dz)
    return len(Z), dict(Counter(map(int, deg))), witness

stats = {mode: Counter() for mode in samples}
defects = {mode: Counter() for mode in samples}
for key, w in tops.items():
    modes = [s for s in samples if key in samples[s]]
    assert below(rho @ MB, w)[0] and all(key[i] < 0 for i in J)
    inside = below(TX, w)
    assert not np.any(inside & (tlen > 2 * len(w))) and np.all(inside[old])
    dx = int(inside.sum())
    q = dx-len(w)
    assert q >= 0
    for s in modes:
        defects[s][(len(w), q)] += 1
    if q:
        continue
    ids = np.flatnonzero(inside & up)
    degrees = {int(r): degree(reflected(X, r), w) for r in ids}
    assert degrees[oldi] == dx and min(degrees.values()) >= dx
    elig = [r for r in degrees if eligible[r]]
    pos = [r for r in degrees if degrees[r] > dx]
    surv = [r for r in pos if eligible[r]]
    gaps = {s: samples[s][key] for s in modes}
    print("retained", gaps, "L", dx, "up/eligible/positive/surviving",
          (len(ids), len(elig), len(pos), len(surv)), flush=True)
    for s in modes:
        stats[s]["retained"] += 1
    if surv:
        for s in modes:
            stats[s]["eligible witness"] += 1
        continue
    if pos:
        r = pos[0]
        witness = (digits(reduce_p(TX[r])), degrees[r])
    else:
        count, hist, witness = upper_scan(w)
        print("  upper coset maxima:", count, "degrees:", hist, flush=True)
    if witness is None:
        for s in modes:
            stats[s]["regular above x"] += 1
        continue
    for s in modes:
        stats[s]["counterexample"] += 1
    print("HIT: gaps", gaps, "x", digits(x), "W", digits(w),
          "length,base degree", (len(w), dx), "witness word,degree", witness,
          "complete eligible list (root 0..6,degree)",
          [(roots[r].tolist(), degrees[r]) for r in elig], flush=True)

for s in samples:
    print(s, "histogram (length,base defect):count", sorted(defects[s].items()),
          "outcomes", dict(stats[s]))
```
