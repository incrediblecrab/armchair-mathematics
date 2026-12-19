```python
from itertools import combinations, product
from math import gcd
import numpy as np

def corners(opposite):
    U = (0, 0)
    V = (1, 1) if opposite else (1, 0)
    return (U, U, V, V, (0, 1), (1, 0) if opposite else (1, 1))

# Choose the first doubled corner U intact, so the puncture d is in 2..5.
# Reserve U for correcting the height and keep both packets at V partial,
# so at least one intact packet remains available to correct the horizontal sum.
seeds = {}
for opp, R in product((False, True), (3, 5, 7)):
    C = corners(opp)
    for d in range(2, 6):
        options = []
        for tail in product(range(R + 1), repeat=4):
            k = (R, 0) + tail
            if sum(k) != 3*R or k[d] == R or not all(0 < k[i] < R for i in (2, 3)):
                continue
            if any(sum(k[i]*C[i][j] for i in range(6)) % 3 for j in (0, 1)):
                continue
            options.append(tail)
        assert options, (opp, R, d)
        seeds[opp, R, d] = min(options, key=lambda t: (sum((2*x-R)**2 for x in t), t))
    print("seed tails", "opposite" if opp else "adjacent", R,
          [seeds[opp, R, d] for d in range(2, 6)])

def profile(m, opp, d, a, h):
    n = 3*m
    delta = h[1] - h[0]
    L = n // gcd(delta, n)  # order of the difference of the intact U heights
    assert L >= 3 and L % 2 == 1 and m % L == 0
    R = 3 + (L-3) % 6
    q, g = (L-R)//6, m//L
    # R -> R+6: add 6 at U and 3 at each of the four other packets.
    k = [m, 0] + [g*(x+3*q) for x in seeds[opp, R, d]]
    y = sum(x*b for x, b in zip(k, h))
    assert y % (3*g) == delta % (3*g) == 0
    s = (-(y//(3*g)) * pow(delta//(3*g), -1, L)) % L
    k[0] -= s
    k[1] += s
    assert sum(k) == n and all(0 <= x <= m-(i == d) for i, x in enumerate(k))
    assert sum(x*b for x, b in zip(k, h)) % n == 0
    assert sum(x*b for x, b in zip(k, a)) % 3 == 0
    assert any(i != d and 0 < k[i] < m for i in (2, 3))
    return k

# Independently count actual 9-element zero sums, not just profiles.
# A height projection on the abstract square has four directions up to sign.
# Fix packet 0 at the origin and remove t=0 from the damaged packet.
I = np.array(list(combinations(range(17), 9)), dtype=np.int16)
tilts = ((0, 1), (1, 0), (1, 1), (1, 2))
for opp in (False, True):
    C = corners(opp)
    tested, low, high, least = 0, None, None, None
    for d in range(2, 6):
        points = [(i, t) for i in range(6) for t in range(3) if (i, t) != (d, 0)]
        ids = np.array([i for i, t in points])[I]
        K = np.stack([(ids == i).sum(axis=1) for i in range(6)], axis=1)
        for A, B in tilts:
            a = tuple(u if B else v for u, v in C)
            b = tuple((A*u+B*v) % 3 for u, v in C)
            x = np.array([a[i]+3*t for i, t in points])
            P, weights = np.unique(K[x[I].sum(axis=1) % 9 == 0], axis=0, return_counts=True)
            H = [(0,) + h for h in product(*(range(v, 9, 3) for v in b[1:]))
                 if h[0] != 0 and h[1] != h[2]]
            counts = weights @ ((P @ np.array(H).T) % 9 == 0)
            for h in H:
                profile(3, opp, d, a, h)
            j = int(counts.argmin())
            if low is None or counts[j] < low:
                low, least = int(counts[j]), (d, a, H[j], profile(3, opp, d, a, H[j]))
            high = max(high or 0, int(counts.max()))
            tested += len(H)
    print("n=9", "opposite" if opp else "adjacent", "ordered normalized cases", tested,
          "exact zero-subset count range", (low, high), "minimum example (d,a,h,k)", least)
```

