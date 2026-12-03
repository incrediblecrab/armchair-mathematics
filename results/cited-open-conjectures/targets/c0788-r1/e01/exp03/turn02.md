```python
from itertools import product
from math import gcd
from collections import Counter
from random import Random

# Construct a core witness, or recognize two affine rows.
# The balanced counts use m-s from each lower fiber and s from each upper
# fiber. Their horizontal sum is 6m mod 4 and their height sum is 4sD mod 4m.
def core_test(m, a):
    D = 1 + sum(a[4:]) - sum(a[:4])
    d = gcd(D, m)
    if d == 1:
        inv = pow(D, -1, m)
        step = 1 if m % 2 == 0 else -1
        for i in range(4):
            j = (i + step) % 4
            for b in range(4, 8):
                c = 4 + (b - 3) % 4
                s = ((a[j] - a[i]) - (a[c] - a[b])) * inv % m
                if s:
                    k = [m-s]*4 + [s]*4
                    k[i] += 1
                    k[j] -= 1
                    k[b] -= 1
                    k[c] += 1
                    return k, "unit: paired transfers"
        return None, "affine"
    if m % 2 == 0:
        s = m // d
        return [m-s]*4 + [s]*4, "nonunit: balanced"

    # At an odd prime p | d the balanced height sum already vanishes.
    # Three disjoint opposite-label transfers let us correct horizontal parity.
    p = next((q for q in range(3, int_sqrt(d)+1, 2) if d % q == 0), d)
    s = (p-1)//2
    pairs = ((0, 2), (1, 3), (4, 6))
    w = [(a[j]-a[i]) % p for i, j in pairs]
    if 0 in w:
        t = [int(i == w.index(0)) for i in range(3)]
        mode = "nonunit: zero coefficient"
    else:
        def center(x):
            return (x+s) % p - s
        r = center(s*w[2]*pow(w[0], -1, p))
        z = center(s*w[2]*pow(w[1], -1, p))
        t = next(v for v in ((r, 0, -s), (0, z, -s), (r, z, 1))
                 if sum(v) % 2)
        mode = "nonunit: three transfers"
    assert sum(x*y for x,y in zip(w,t)) % p == 0 and sum(t) % 2
    k = [p-s]*4 + [s]*4
    for (i,j), v in zip(pairs,t):
        k[i] -= v
        k[j] += v
    return [v*(m//p) for v in k], mode

from math import isqrt as int_sqrt

# Increase the integer sum of the first k indices by exactly delta.
def choose_indices(M, k, delta):
    assert 0 < k < M and 0 <= delta <= k*(M-k)
    q, r = divmod(delta, k)
    return [i+q+(i >= k-r) for i in range(k)]

def check(m, a, all_extensions):
    n = 4*m
    h = [j//4+4*v for j,v in enumerate(a)]
    k, mode = core_test(m, a)
    if k is not None:
        assert sum(k) == n and all(0 <= v <= m for v in k)
        assert sum(y*v for y,v in zip(h,k)) % n == 0
        base = sum((p%4)*v + 2*v*(v-1) for p,v in enumerate(k))
        assert base % 4 == 0
        f = next(i for i,v in enumerate(k) if 0 < v < m)
        ts = choose_indices(m, k[f], (-base//4) % m)
        points = [(p%4+4*t, h[p]) for p,v in enumerate(k)
                  for t in (ts if p == f else range(v))]
        assert len(set(points)) == n and all(0 <= x < n for x,y in points)
        assert sum(x for x,y in points) % n == sum(y for x,y in points) % n == 0
        return mode, 0

    slope, gap = (h[1]-h[0]) % n, (h[4]-h[0]) % n
    assert 4*slope % n == 0 and gcd(gap,n) == 1
    assert all((h[p]-h[0]-slope*(p%4)-gap*(p//4)) % n == 0 for p in range(8))
    # In affine coordinates the extra height V is neither 0 nor 1.
    # Build n-V upper points and V-1 lower points, then map them back.
    checked = 0
    for u in (range(4) if all_extensions else (0,)):
        for V in (range(2,n) if all_extensions else (2,n-1)):
            v = (h[0] + slope*u + gap*V) % n
            lo, hi = V-1, n-V
            delta = (-u-hi*(hi-1)//2-lo*(lo-1)//2) % n
            points = ([(u,v)] + [(x,h[x%4]) for x in choose_indices(n,lo,delta)]
                      + [(x,h[4+x%4]) for x in range(hi)])
            assert len(set(points)) == n
            assert sum(x for x,y in points) % n == sum(y for x,y in points) % n == 0
            checked += 1
    return mode, checked

for m in range(2,9):
    modes, extensions = Counter(), 0
    for tail in product(range(m), repeat=7):
        mode, e = check(m, (0,)+tail, True)
        modes[mode] += 1
        extensions += e
    print("exhaustive", m, dict(modes), "outside classes checked", extensions, flush=True)

rng = Random(20261203)
for m in (9, 15, 21, 25, 27, 35, 45, 49, 63, 81, 101, 105, 121, 125):
    modes = Counter()
    for trial in range(400):
        a = [0]+[rng.randrange(m) for _ in range(7)]
        if trial % 2 == 0:
            a[7] = (sum(a[:4])-sum(a[4:7])-1) % m  # force D = 0 mod m
        mode, _ = check(m, a, False)
        modes[mode] += 1
    print("larger odd parameter", m, dict(modes), flush=True)
```
