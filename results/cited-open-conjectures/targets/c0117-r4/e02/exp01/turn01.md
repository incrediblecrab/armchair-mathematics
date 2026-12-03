```python
from fractions import Fraction
from math import comb, factorial

H = 57
# Occupied positions are lambda_i + H - i for i=1,...,H, padding with zero parts.
dims = {(1 << H) - 1: 1}
P = {}
for r in range(1, H + 1):
    nxt = {}
    for shape, f in dims.items():
        movable = shape & ~(shape >> 1)
        while movable:
            bit = movable & -movable
            child = shape + bit  # Move this bead one vacant position to the right.
            nxt[child] = nxt.get(child, 0) + f
            movable ^= bit
    dims = nxt
    row = [0] * (H + 1)
    for shape, f in dims.items():
        row[shape.bit_length() - H] += f * f
    assert sum(row) == factorial(r)
    assert sum(row[:3]) == comb(2 * r, r) // (r + 1)
    P[r] = row
del dims, nxt

results = []
for s in range(48, 57):
    left, mid, right = P[s-1], P[s], P[s+1]
    band = []
    for t in range(s | 1, 3*s//2 + 1, 2):
        A = B = 0
        losses = []
        npairs = 0
        for a in range(max(1, t-s-1), t//2 + 1):
            b = t - a
            shifted = left[a]*right[b] + left[b]*right[a]
            unshifted = 2*mid[a]*mid[b]
            A += shifted
            B += unshifted
            npairs += 1
            if shifted < unshifted:
                losses.append((a, b, shifted-unshifted))
        assert A == sum(left[a]*right[t-a] for a in range(1, s) if 1 <= t-a <= s+1)
        assert B == sum(mid[a]*mid[t-a] for a in range(1, s+1) if 1 <= t-a <= s)
        band.append((Fraction(A, B), s, t, A, B, npairs, losses))
    results.extend(band)
    increases = sum(y[0] > x[0] for x, y in zip(band, band[1:]))
    decreases = sum(y[0] < x[0] for x, y in zip(band, band[1:]))
    print("s, cases, first_t, last_t, min_t, increases, decreases:",
          s, len(band), band[0][2], band[-1][2], min(band)[2], increases, decreases)

results.sort()
ratio, s, t, A, B, npairs, losses = results[0]
print("total, A<B, A=B, A>B:", len(results),
      sum(v[3] < v[4] for v in results), sum(v[3] == v[4] for v in results),
      sum(v[3] > v[4] for v in results))
print("lowest five (s,t,approx ratio), ranked exactly:",
      [(v[1], v[2], float(v[0])) for v in results[:5]])
print("minimum multiplicity:", sum(v[0] == ratio for v in results))
print("minimum (m,n,t,A,B):", (s, s, t, A, B))
print("A-B:", A-B)
print("negative pairs / supported pairs:", len(losses), "/", npairs)
print("losses (a,b,contribution):", losses)
print("cases with a negative pair:", sum(bool(v[6]) for v in results))
```
