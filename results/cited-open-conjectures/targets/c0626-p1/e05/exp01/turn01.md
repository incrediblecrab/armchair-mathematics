```python
import itertools as it
import math
from functools import lru_cache
import numpy as np

# Group elements are integers with coordinate i in ternary digit i (least significant first).
G = 3**7
E = np.arange(G)
D = ((E[:, None] // (3**np.arange(7))) % 3).astype(np.uint8)
A = np.zeros((G, G), dtype=np.uint16)
for j in range(7):
    A += ((D[:, j, None] + D[None, :, j]) % 3).astype(np.uint16) * 3**j
neg = A[E, E]
NA = neg[A]
n1 = (D == 1).sum(axis=1).astype(np.uint8)
n2 = (D == 2).sum(axis=1).astype(np.uint8)
# A systematic generator row is (r | e_i), so sum(r) = 2.
R = np.flatnonzero(D.sum(axis=1) % 3 == 2)
rows = [tuple(map(int, D[r])) for r in R]
keys = [(int(n1[r])*8 + int(n2[r]))*3 for r in R]
pp, mm = n1[A[:, R]], n2[A[:, R]]

def mask(flags):
    return int.from_bytes(np.packbits(flags, bitorder="little").tobytes(), "little")

@lru_cache(None)
def constraints(p0, m0):
    p, m = pp + p0, mm + m0
    z = (p + 2*m != 15) & (2*p + m != 15)  # allowed if total tag is zero
    nz = p != m                             # allowed if total tag is nonzero
    def pack(a):
        return [int.from_bytes(b.tobytes(), "little")
                for b in np.packbits(a, axis=1, bitorder="little")]
    return pack(z), pack(nz)

@lru_cache(None)
def colmask(eq):
    return mask([all(not (eq >> j & 1) or row[j] <= row[j+1] for j in range(6))
                 for row in rows])

@lru_cache(None)
def ordermask(last, tag):
    return mask([k + tag >= last for k in keys])

@lru_cache(None)
def tie_orders(ks):
    groups = [tuple(i for i, _ in g) for _, g in
              it.groupby(enumerate(ks), key=lambda x: x[1])]
    return tuple(sum(blocks, ()) for blocks in it.product(*(it.permutations(g) for g in groups)))

def canon(ids, tags):
    ks = tuple(keys[i] + t for i, t in zip(ids, tags))
    if len(set(ks)) == len(ks):
        return ks, ids  # columns are already sorted
    rr = [rows[i] for i in ids]
    return ks, min(tuple(sorted(zip(*(rr[i] for i in perm)))) for perm in tie_orders(ks))

# Quotient only by permutations of the seven prefix columns and of systematic rows
# (with their pivot columns). Never discard a tag merely because the untagged code agrees.
level = [((), (), (0,)*7)]
six = []
for d in range(7):
    coeff = D[:3**d, :d].astype(np.int16)
    filters = [constraints(int(p)+1, int(m)) for p, m in zip(n1[:3**d], n2[:3**d])]
    seen = set()
    nxt = []
    for ids, tags, cols in level:
        eq = sum((cols[j] == cols[j+1]) << j for j in range(6))
        last = keys[ids[-1]] + tags[-1] if ids else -1
        g0, g1, g2 = (colmask(eq) & ordermask(last, q) for q in range(3))
        words = np.zeros(1, dtype=np.uint16)
        for i in ids:
            r = R[i]
            words = np.concatenate((words, A[r, words], A[neg[r], words]))
        cancel = ((-coeff @ np.asarray(tags, dtype=np.int16)) % 3).tolist()
        # Test all old combinations plus the new row. Negation covers coefficient 2.
        for w, q, (Z, N) in zip(words.tolist(), cancel, filters):
            z, n = Z[w], N[w]
            if q == 0:
                g0 &= z; g1 &= n; g2 &= n
            elif q == 1:
                g0 &= n; g1 &= z; g2 &= n
            else:
                g0 &= n; g1 &= n; g2 &= z
            if not (g0 or g1 or g2):
                break
        for tag, bits in enumerate((g0, g1, g2)):
            while bits:
                bit = bits & -bits
                bits -= bit
                i = bit.bit_length() - 1
                ii, tt = ids + (i,), tags + (tag,)
                sig = canon(ii, tt)
                if sig not in seen:
                    seen.add(sig)
                    nxt.append((ii, tt, tuple(3*x+y for x, y in zip(cols, rows[i]))))
    level = nxt
    print("depth", d+1, "tagged representatives", len(level), flush=True)
    if d+1 == 6:
        six = level

print("depth-six generators (ternary prefix IDs, row tags):",
      [(tuple(int(R[i]) for i in ids), ts) for ids, ts, _ in six], flush=True)
assert not level, "A rank-seven tagged case needs further testing"

def profile(seq, degree=15):
    P = np.zeros((degree+1, G), dtype=np.int64)
    P[0, 0] = 1
    for g in seq:
        P[1:] += P[:-1][:, A[neg[g]]]
    assert list(P.sum(axis=1)) == [math.comb(len(seq), j) for j in range(degree+1)]
    return P

best = math.inf
best_count = cases = zeros = 0
example = None
per_core = []
for ids, tags, _ in six:
    # First six prefix coordinates give six complementary dual rows; the
    # seventh dual row is replaced by all-ones. Put the tag on pivot positions.
    U = [3**i for i in range(6)] + [0] + [
        729*t + sum((-x % 3)*3**j for j, x in enumerate(rows[i][:6]))
        for i, t in zip(ids, tags)]
    P = profile(U*2)
    h = 0
    for g in U:
        h = int(A[h, g])
    s = int(neg[A[h, 729]])  # a+b=s
    assert P[15, 0] == P[13, neg[s]] == 0
    common = P[15, 0] + P[13, neg[s]] + P[14, neg] + P[12, NA[s]]
    local_best = math.inf
    for a, b in enumerate(A[s, neg].tolist()):
        if a >= b:
            continue
        N = common + P[14, neg[a]] + P[14, neg[b]] + P[13, NA[a]] + P[13, NA[b]]
        N[a] = N[b] = 10**12
        cases += 2*(G-2)  # both orders of a,b give identical counts
        zeros += 2*int(np.count_nonzero(N == 0))
        v = int(N.min())
        local_best = min(local_best, v)
        if v <= best:
            if v < best:
                best, best_count = v, 0
                example = (U, a, b, int(N.argmin()))
            best_count += 2*int(np.count_nonzero(N == v))
    per_core.append(local_best)

from collections import Counter
print("minimum distribution over tagged representatives:", sorted(Counter(per_core).items()))
print("ordered distinct singleton cases", cases, "zero cases", zeros,
      "minimum", best, "ordered minimizers", best_count)
if example is not None:
    U, a, b, c = example
    check = int(profile(U*2 + [a,b,c])[15,0])
    assert check == best
    print("minimum example U,a,b,c (least-significant ternary digit first):",
          U, a, b, c, "direct indexed N15", check)
```
