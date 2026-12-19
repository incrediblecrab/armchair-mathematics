```python
from math import comb
from itertools import combinations
from functools import lru_cache
import numpy as np

def S(d, k):
    return sum(comb(d, j) for j in range(min(k, d) + 1))

def I(m, t):
    d = m - (m-t) % 2
    return (1 << (m-d)) * S(d, (d-t)//2)

products = {m: I(m, 2)*I(36-m, 6) for m in range(2, 31)}
P = max(products.values())
print("product benchmark and maximizing splits:", P, [m for m in products if products[m] == P])

# High-order bits correspond to earlier coordinates in the simplicial order.
left = sorted(range(32), key=lambda v: (v.bit_count(), -v))
U = np.full((33, 33), -1, dtype=np.int16)
U[1:, 1:] = [[(v | w).bit_count() for w in left] for v in left]
U = U.cummax(axis=0).cummax(axis=1) if hasattr(U, "cummax") else np.maximum.accumulate(np.maximum.accumulate(U, axis=0), axis=1)

# A right menu item is represented by eight tail-rank caps on the other 23 bits.
pc = [i.bit_count() for i in range(32)]
menu = {}
for k in range(27):
    for h in range(9):
        caps = tuple(min(23, max(-1, k-1-pc[t]+int(t >= 8-h))) for t in range(8))
        y = sum(S(23, c) for c in caps)
        assert y not in menu or menu[y] == caps
        menu[y] = caps
Y = np.array(sorted(menu), dtype=np.int64)
caps = np.array([menu[int(y)] for y in Y], dtype=np.int16)
M = len(Y)
V = np.full((M, M), -1, dtype=np.int16)
for t in range(8):
    for u in range(8):
        a, b = caps[:, t, None], caps[None, :, u]
        v = np.where((a >= 0) & (b >= 0), pc[t | u]+np.minimum(23, a+b), -1)
        V = np.maximum(V, v)
assert np.all(V == V.T) and np.all(V[1:] >= V[:-1])
assert all(S(26, k) in menu for k in range(27))

# C[b,i] is the largest partner index compatible with index i at union bound b.
def partner_table(table, d):
    return np.array([np.sum(table <= b, axis=1)-1 for b in range(d+1)], dtype=np.int64)

C, D = partner_table(U, 5), partner_table(V, 26)
L = np.array([[min(5, 3+pc[z & w]) for w in range(32)] for z in range(32)])
R = np.array([[25-pc[z | w] for w in range(32)] for z in range(32)])
x0 = np.array([S(5, pc[z & 7]) for z in range(32)])
j0 = np.array([np.searchsorted(Y, S(26, 11-pc[z & 24])) for z in range(32)])
assert int(x0 @ Y[j0]) == P == 4305482709
assert np.all(U[x0[:, None], x0] <= L) and np.all(V[j0[:, None], j0] <= R)
print("menu sizes; baseline left and right private sizes:",
      (33, M), sorted(set(x0.tolist())), sorted(set(Y[j0].tolist())))
print("baseline minimum intersection, minimum common omissions:",
      min(5+pc[z&w]-int(U[x0[z], x0[w]]) for z in range(32) for w in range(z+1)),
      min(31-pc[z|w]-int(V[j0[z], j0[w]]) for z in range(32) for w in range(z+1)))

# Independent certificate: unrank the last set in each segment and maximize
# union at the two top ranks by a bit DP. If either rank is lower, that
# entire lower rank is available and its maximum is min(d, k+l-1).
@lru_cache(None)
def endpoint(d, a):
    k = 0
    while a > comb(d, k):
        a -= comb(d, k)
        k += 1
    r, word = k, 0
    for bit in reversed(range(d)):
        c = comb(bit, r-1) if r else 0
        if a <= c:
            word |= 1 << bit
            r -= 1
        else:
            a -= c
    assert a == 1 and r == 0
    return k, word

@lru_cache(None)
def independent_U(d, a, b):
    if not a or not b:
        return -1
    k, A = endpoint(d, a)
    l, B = endpoint(d, b)
    @lru_cache(None)
    def dp(i, r, s, tightA, tightB):
        if not (0 <= r <= i and 0 <= s <= i):
            return -100
        if not i:
            return 0
        f, g = (A >> (i-1)) & 1, (B >> (i-1)) & 1
        return max((u | v) + dp(i-1, r-u, s-v, tightA and u == f, tightB and v == g)
                   for u in (0, 1) if not tightA or u >= f
                   for v in (0, 1) if not tightB or v >= g)
    return max(min(d, k+l-1), dp(d, k, l, True, True))

def certificate(x, j):
    pairs = [(int(a), int(Y[b])) for a, b in zip(x, j)]
    occupied = [z for z in range(32) if all(pairs[z])]
    mi, mz = (37, None), (37, None)
    for z in occupied:
        for w in occupied:
            if w > z:
                continue
            a, b = pairs[z]
            c, e = pairs[w]
            mi = min(mi, (5+pc[z&w]-independent_U(5, min(a,c), max(a,c)), (z,w)))
            mz = min(mz, (31-pc[z|w]-independent_U(26, min(b,e), max(b,e)), (z,w)))
    size = sum(a*b for a,b in pairs)
    print("IMPROVEMENT:", size, "minimum intersection and common omissions (with witnesses):", mi, mz)
    print("32 (x,y) pairs, trace masks 0 through 31:", pairs)
    assert size > P and mi[0] >= 2 and mz[0] >= 6

# Exact joint-insertion search: for each class of baseline-equivalent
# traces, pin ANY nonempty subset T of it to ANY one new rectangle (a,Y[b]).
# Optimize every other rectangle subject to being contained in its original
# rectangle. Clipping both indices is exact and charges shared losses once.
A = np.arange(33)[:, None]
gain = A * Y[None, :]
classes = {}
for z in range(32):
    classes.setdefault((pc[z & 7], pc[z & 24]), []).append(z)
best = {}
best_break = None
tested = 0
for group in classes.values():
    z0 = group[0]
    for h in range(1, len(group)+1):
        for T in combinations(group, h):
            ix = list(T)
            ls, rs = L[ix].min(axis=0), R[ix].min(axis=0)
            valid = ((np.diag(U)[:, None] <= min(ls[ix])) &
                     (np.diag(V)[None, :] <= min(rs[ix])) &
                     (gain > int(x0[z0])*int(Y[j0[z0]])))
            tested += int(valid.sum())
            if not valid.any():
                continue
            score = h*gain
            for w in range(32):
                if w not in T:
                    cx = np.minimum(x0[w], C[ls[w]])
                    cy = Y[np.minimum(j0[w], D[rs[w]])]
                    score = score + cx[:, None]*cy[None, :]
            def winner(mask):
                if not mask.any():
                    return None
                scores = np.where(mask, score, -1)
                a, b = map(int, np.unravel_index(scores.argmax(), scores.shape))
                return int(scores[a,b]), T, a, int(Y[b])
            rec = winner(valid)
            if h not in best or rec[0] > best[h][0]:
                best[h] = rec
            br = winner(valid & (A > x0[z0]))
            if br is not None and (best_break is None or br[0] > best_break[0]):
                best_break = br
            if rec[0] > P:
                _, _, a, y = rec
                b = int(np.searchsorted(Y, y))
                x = np.minimum(x0, C[ls, a])
                j = np.minimum(j0, D[rs, b])
                x[ix], j[ix] = a, b
                certificate(x, j)
                raise SystemExit
print("feasible locally enlarging proposals searched:", tested)
print("best by number of pinned traces: (size, trace masks, x, y)")
for h, rec in sorted(best.items()):
    print(h, rec, "deficit", P-rec[0])
print("best breaking the original left 8-block cap:", best_break,
      "deficit", None if best_break is None else P-best_break[0])
```
