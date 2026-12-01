```python
from itertools import combinations, product
from math import comb
import numpy as np
from scipy.sparse import csr_matrix

# Bit w-1 of D deletes w<<2; bit w of A adds 33^(w<<2).
gl = []
for a, b, c in product(range(1, 8), repeat=3):
    p = tuple((a if w & 1 else 0) ^ (b if w & 2 else 0) ^
              (c if w & 4 else 0) for w in range(8))
    if len(set(p)) == 8:
        gl.append(p)
assert len(gl) == 168
translations = [[sum(1 << (w ^ t) for w in range(8) if mask >> w & 1)
                 for mask in range(256)] for t in range(8)]
seen, reps, weights = set(), [], []
for D, A in product(range(128), range(256)):
    if (D, A) in seen:
        continue
    orbit = set()
    for p in gl:
        d = sum(1 << (p[w]-1) for w in range(1, 8) if D >> (w-1) & 1)
        a = sum(1 << p[w] for w in range(8) if A >> w & 1)
        orbit.update((d, tr[a]) for tr in translations)
    assert not (orbit & seen)
    seen.update(orbit)
    reps.append((D, A))
    weights.append(len(orbit))
assert len(seen) == 32768 and len(reps) == 172

# Enumerate reduced binary bases, then pull back every coordinate hyperplane.
n = [1]
lower, inc = {}, {}
last = {1: 0}  # point-set bitmask {0}
atoms = []
for k in range(1, 8):
    kernels = [[i for i in range(1 << k) if not ((i & a).bit_count() & 1)]
               for a in range(1, 1 << k)]
    lookup, covers = {}, []
    for piv in combinations(range(7), k):
        pivmask = sum(1 << p for p in piv)
        choices = [[v for v in range(1 << p, 2 << p)
                    if (v & pivmask) == 1 << p] for p in piv]
        for basis in product(*choices):
            pts = [0]
            for v in basis:
                pts += [u ^ v for u in pts]
            bits = [1 << u for u in pts]
            key = sum(bits)
            assert key not in lookup
            lookup[key] = len(covers)
            covers.append([last[sum(bits[i] for i in ker)] for ker in kernels])
            if k == 1:
                atoms.append(basis[0])
    last = lookup
    n.append(len(covers))
    lower[k] = np.asarray(covers, dtype=np.int32)
    width = (1 << k) - 1
    C = csr_matrix((np.ones(n[k]*width, dtype=np.int64), lower[k].ravel(),
                    np.arange(n[k]+1, dtype=np.int32)*width),
                   shape=(n[k], n[k-1]))
    C.sort_indices()
    inc[k, k-1] = C
    for j in range(k-1):
        I = C @ inc[k-1, j]
        assert np.all(I.data == (1 << (k-j))-1)
        I.data.fill(1)
        inc[k, j] = I
assert n == [1, 127, 2667, 11811, 11811, 2667, 127, 1]
print("orbit count, total mask pairs, ambient subspaces:", len(reps), sum(weights), n,
      flush=True)

base = {v for v in range(1, 128) if v < 32 or v % 4 == 0}
def ground(D, A):
    return ((base - {w << 2 for w in range(1, 8) if D >> (w-1) & 1}) |
            {33 ^ (w << 2) for w in range(8) if A >> w & 1})

def lift(k, j, v):
    return (inc[k, j] @ v.reshape(n[j], -1)).reshape(n[k], *v.shape[1:])

# Each fixed-rank-set chain count is at most the ambient full flag count.
# Even summing over rank sets with polynomial weights is safe in signed int64.
fullflags = 1
for k in range(1, 8):
    fullflags *= (1 << k)-1
assert fullflags * 2**7 * 2**7 * 8 < 2**63

rows = []
for start in range(0, len(reps), 8):
    batch = reps[start:start+8]
    B = len(batch)
    points = np.array([[int(v in E) for v in atoms]
                       for E in (ground(*pair) for pair in batch)], dtype=np.int64).T.copy()
    valid = [np.ones((1, B), dtype=bool), points.astype(bool)]
    prev = points.astype(np.int16)
    for k in range(2, 8):
        cnt = lift(k, 1, points).astype(np.int16)
        # E intersect S spans S iff no hyperplane of S contains all those points.
        valid.append(cnt > prev[lower[k]].max(axis=1))
        prev = cnt
    assert valid[7].all()

    F = [np.ones((1, B, 1), dtype=np.int64)]
    flags = [None]
    for k in range(1, 8):
        fk = np.zeros((n[k], B, k+1), dtype=np.int64)
        for j in range(k):
            gap = k-j
            sub = lift(k, j, F[j])
            if gap % 2 == 0:
                sub = -sub
            for shift in range(gap+1):
                fk[:, :, shift:shift+j+1] += sub
        F.append(fk * valid[k][:, :, None])

        # Independent rank-selected chain counts, grouped by last internal rank.
        f = np.empty((n[k], B, 1 << (k-1)), dtype=np.int64)
        f[:, :, 0] = 1
        for j in range(1, k):
            f[:, :, (1 << (j-1)):(1 << j)] = lift(k, j, flags[j])
        flags.append(f * valid[k][:, :, None])

    H = np.zeros((B, 8), dtype=np.int64)
    for j in range(8):
        H[:, 7-j:] += (-1)**(7-j) * F[j].sum(axis=0)
    assert not H[:, 7].any() and np.array_equal(H[:, :7], H[:, 6::-1])

    beta = flags[7][0].copy()
    for bit in (1, 2, 4, 8, 16, 32):
        for s in range(64):
            if bit & s:
                beta[:, s] -= beta[:, s ^ bit]
    assert (beta >= 0).all()
    gflag = np.zeros((B, 4), dtype=np.int64)
    for s in range(32):
        if not (s & (s << 1)):
            gflag[:, s.bit_count()] += beta[:, 63 ^ s]

    for i, pair in enumerate(batch):
        h = tuple(map(int, H[i, :7]))
        g = []
        for j in range(4):
            g.append(h[j] - sum(g[t]*comb(6-2*t, j-t) for t in range(j)))
        assert tuple(g) == tuple(gflag[i])
        d, c, b, a = g  # descending cubic is a*t^3+b*t^2+c*t+d
        disc = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
        rows.append((pair, tuple(g), h, disc, d-c+b-a, a-10*b+100*c-1000*d))

print("distinct G; flag cross-checks:", len({r[1] for r in rows}), len(rows))
for label, f in [
    ("discriminant", lambda r: r[3]),
    ("G(-1)", lambda r: r[4]),
    ("-1000 G(-1/10)", lambda r: r[5]),
    ("G(0)", lambda r: r[1][0]),
    ("cubic leading coefficient", lambda r: r[1][3]),
]:
    lo, hi = min(rows, key=f), max(rows, key=f)
    print(label, "range", (f(lo), f(hi)), "attaining masks", lo[0], hi[0],
          "nonpositive count", sum(f(r) <= 0 for r in rows))
print("sample rows (masks, ascending G, ascending H*, disc, G(-1), -1000G(-1/10)):")
for pair in ((0, 0), (0, 255), (127, 0), (127, 255)):
    print(next(r for r in rows if r[0] == pair))
for r in rows:
    if r[3] <= 0 or min(r[1]) <= 0:
        print("exception:", r)
```
