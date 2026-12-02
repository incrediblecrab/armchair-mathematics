```python
from fractions import Fraction
from functools import cache

# Vector v encodes sum_i x_i 2^(i-1); a point set has bit v set.
def points(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length() - 1
        bits ^= b

@cache
def rank(bits):
    pivots = [0] * 5
    for v in points(bits):
        while v:
            i = v.bit_length() - 1
            if not pivots[i]:
                pivots[i] = v
                break
            v ^= pivots[i]
    return sum(bool(p) for p in pivots)

levels = [{0}]
for d in range(5):
    nxt = set()
    for U in levels[-1]:
        us = (0, *points(U))
        for v in range(1, 32):
            if not U & (1 << v):
                nxt.add(U | sum(1 << (u ^ v) for u in us))
    levels.append(nxt)
assert list(map(len, levels)) == [1, 31, 155, 155, 31, 1]

spaces = [U for level in levels for U in sorted(level)]
dims = [d for d, level in enumerate(levels) for _ in level]
bydim = [[i for i, d in enumerate(dims) if d == j] for j in range(6)]
N = len(spaces)
lower = [[j for j in range(i) if spaces[j] & U == spaces[j]]
         for i, U in enumerate(spaces)]
upper = [[] for _ in spaces]
for i in range(N):
    for j in lower[i]:
        upper[j].append(i)
lines = {i: [j for j in lower[i] if dims[j] == 2] for i in bydim[4]}

base = sum(1 << v for v in (*range(1, 8), 8, 16))
switches = [v for v in range(1, 32) if v & 1 and v & 24]
assert len(switches) == 12

def ground(mask):
    return base | sum(1 << switches[k] for k in points(mask))

def invariants(mask):
    S = ground(mask)
    active = [rank(S & U) == d for U, d in zip(spaces, dims)]
    lo, hi = [0] * N, [0] * N
    lo[0] = hi[-1] = 1
    for i in range(1, N):
        if active[i]:
            lo[i] = -sum(lo[j] for j in lower[i])
    for i in range(N - 2, -1, -1):
        if active[i]:
            hi[i] = -sum(hi[j] for j in upper[i])
    assert lo[-1] == hi[0] < 0
    m = -lo[-1]
    W = tuple(sum(abs(lo[i] * hi[i]) for i in bydim[d]) for d in (1, 2, 3))
    f2, f4 = (sum(active[i] for i in bydim[d]) for d in (2, 4))
    f24 = sum(sum(active[j] for j in lines[i]) for i in bydim[4] if active[i])
    A, B = sum(W) - 3*m, f24 - f2 - f4 + 1
    return m, A, B, W, (f2, f4, f24)

# Independent definition-level check: deduplicate all traces U intersect S,
# form K_st = (-1)^d sum_w mu(s,w) x^(rk(w)-rk(s)),
# then solve (-bar K) H = identity for its top column.
def direct_H(mask):
    S = ground(mask)
    flats = sorted({U & S for U in spaces}, key=lambda F: (rank(F), F))
    r = list(map(rank, flats))
    n = len(flats)
    pred = [[j for j in range(i) if flats[j] & F == flats[j]]
            for i, F in enumerate(flats)]
    succ = [[] for _ in flats]
    for i in range(n):
        for j in pred[i]:
            succ[j].append(i)
    H = [None] * n
    H[-1] = [1]
    for s in range(n - 2, -1, -1):
        mu = {s: 1}
        h = [0] * (5 - r[s])
        for t in succ[s]:
            d = r[t] - r[s]
            a = [0] * (d + 1)
            for w in pred[t]:
                if w in mu:
                    a[r[w] - r[s]] += mu[w]
            mu[t] = a[d] = -sum(a)
            sign = (-1)**d
            q = 0
            for k in range(d):
                q -= sign * a[k]  # coefficient of x^k in K_st/(x-1)
                for j, c in enumerate(H[t]):
                    h[k + j] += q*c
            assert q == sign * a[d]
        H[s] = h
    return tuple(H[0])

data = [invariants(mask) for mask in range(4096)]
assert data[0][:3] == (8, 106, 54)
assert all(min(row[:3]) > 0 for row in data)
ratios = [Fraction(4*m*B, A*A) for m, A, B, _, _ in data]
deltas = [A*A - 4*m*B for m, A, B, _, _ in data]
peak = max(ratios)
winners = [mask for mask, q in enumerate(ratios) if q == peak]

print("switch vectors in low-to-high mask bit order:", switches)
print("masks:", len(data), "maximum 4mB/A^2:", peak,
      "number attaining maximum:", len(winners))
print("first maximizing mask:", format(winners[0], "012b"),
      "selected switches:", [switches[k] for k in points(winners[0])])
print("minimum discriminant:", min(deltas),
      "negative:", sum(d < 0 for d in deltas), "zero:", deltas.count(0))
for mask in sorted({0, winners[0], 4095}):
    m, A, B, W, f = data[mask]
    H = direct_H(mask)
    assert H == (m, 4*m+A, 6*m+2*A+B, 4*m+A, m)
    print(f"mask={mask:012b} (m,A,B)={(m,A,B)} W123={W} "
          f"(f2,f4,f24)={f} delta={deltas[mask]} H_ascending={H}")
print("maximum ratio at each switch count 0..12:",
      [str(max(q for mask, q in enumerate(ratios) if mask.bit_count() == k))
       for k in range(13)])
```
