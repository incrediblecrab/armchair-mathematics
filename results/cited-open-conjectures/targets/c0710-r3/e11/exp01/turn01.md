```python
import numpy as np
from math import isqrt

N = 100
offset = np.arange(-99, 100, dtype=np.int64)
bench = [i for i in range(N) if isqrt(1 + 24*i)**2 == 1 + 24*i]
print("benchmark indices:", bench, flush=True)

# Order pairs by starting index, breaking ties by gap. Swapping the
# pairs inverts R, so it does not change positive rational solvability.
D, E, F = np.ogrid[1:100, 1:100, 0:99]
d, e, f = np.nonzero((E + F <= 99) & ((F > 0) | (D <= E)))
d, e = d + 1, e + 1
span = np.maximum(d, e + f)
baseB = 4*(d - e - 2*f)
d4, e4 = 4*d*d, 4*e*e
print("ordered geometries:", len(d), flush=True)

# Each bit is an offset in [-99,99]. Only discard a root if its entire
# union of feasible windows has fewer than 17 modularly possible hits.
groups = ((64, 63, 65, 11), (17, 19, 23, 29), (31, 37, 41, 43))
tables = {}
for group in groups:
    for p in group:
        v = np.arange(p, dtype=np.int32)
        sq = np.zeros(p, dtype=bool)
        sq[v*v % p] = True
        terms = v[:, None, None] + v[None, :, None]*offset.astype(np.int32)
        tables[p] = np.packbits(sq[terms % p], axis=2)
legal = np.packbits(offset >= np.arange(100)[:, None] - 99, axis=1)
pop = np.array([v.bit_count() for v in range(256)], dtype=np.uint8)

roots = [0, 0]
placements = [0, 0]
remaining = [0]*len(groups)
identities = exact_placements = wins = 0
best_exact = -1
witness = None

def audit(ids, num, den, linear, s):
    global exact_placements, wins, best_exact, witness
    pos = ((num > 0) & (den > 0)) | ((num < 0) & (den < 0))
    if not pos.any():
        return
    ids, num, den = ids[pos], np.abs(num[pos]), np.abs(den[pos])
    L = span[ids]
    roots[linear] += len(ids)
    placements[linear] += int((100 - L).sum())

    # u^2/q = sR/2 = m/n. The reconstructed first starting square
    # is X=(nd-m)^2, with common difference Q=4mn.
    m, n = s*num, 2*den
    g = np.gcd(m, n)
    m, n = m//g, n//g
    assert int(m.max()) < 400_000_000 and int(n.max()) < 700_000
    X, Q = (n*d[ids] - m)**2, 4*m*n
    bits = legal[L]
    for j, group in enumerate(groups):
        for p in group:
            bits &= tables[p][X % p, Q % p]
        keep = pop[bits].sum(axis=1) >= 17
        remaining[j] += int(keep.sum())
        if not keep.any():
            return
        bits, X, Q, L = bits[keep], X[keep], Q[keep], L[keep]

    exact_placements += int((100 - L).sum())
    for lo in range(0, len(L), 512):
        sl = slice(lo, lo + 512)
        y = X[sl, None] + Q[sl, None]*offset
        z = np.maximum(y, 0)
        r = np.sqrt(z).astype(np.int64)
        r -= (r*r > z)
        rr = r*r
        assert np.all(rr <= z) and np.all(z < (r+1)*(r+1))
        prefix = np.zeros((len(y), 200), dtype=np.int16)
        np.cumsum(rr == y, axis=1, dtype=np.int16, out=prefix[:, 1:])
        counts = prefix[:, 100:] - prefix[:, :-100]
        counts[np.arange(100) < L[sl, None]] = 0
        best_exact = max(best_exact, int(counts.max()))
        win = counts >= 17
        wins += int(win.sum())
        if win.any() and witness is None:
            row, col = map(int, np.argwhere(win)[0])
            q = int(Q[lo + row])
            a = int(X[lo + row]) + (col - 99)*q
            hits = [(i, isqrt(a+i*q)) for i in range(100)
                    if a+i*q >= 0 and isqrt(a+i*q)**2 == a+i*q]
            witness = (a, q, hits)

for s in range(1, 397):
    A, B, C = e4 - s*s, s*baseB, s*s - d4
    disc = B*B - 4*A*C
    z = np.maximum(disc, 0)
    h = np.sqrt(z).astype(np.int64)
    h -= (h*h > z)
    hh = h*h
    assert np.all(hh <= z) and np.all(z < (h+1)*(h+1))
    i = np.flatnonzero((A != 0) & (disc == hh))
    audit(i, -B[i] + h[i], 2*A[i], 0, s)
    i = i[h[i] != 0]
    audit(i, -B[i] - h[i], 2*A[i], 0, s)
    i = np.flatnonzero((A == 0) & (B != 0))
    audit(i, -C[i], B[i], 1, s)
    identities += int(((A == 0) & (B == 0) & (C == 0)).sum())

print("polynomials, identities:", 396*len(d), identities)
print("positive roots [quadratic, linear], total:", roots, sum(roots))
print("placements [quadratic, linear], total:", placements, sum(placements))
print("roots surviving successive modular groups:", remaining)
print("exactly scanned survivor placements, largest count:", exact_placements, best_exact)
print("placements with >=17, first witness (a,q,index/root pairs):", wins, witness)
```
