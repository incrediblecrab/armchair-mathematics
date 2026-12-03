```python
from math import comb, factorial, isqrt

def candidates(n):
    q = isqrt(2 * (2*n - 1)**2)
    lo = (4*n + 2 - q) // 2
    nearest = (4*n + 3 - q) // 2
    return lo, nearest

def V(n, j):
    assert n < 2*j + 2
    s = n - j
    term = comb(n, j)**2 * factorial(s)
    total = term
    for ell in range(1, s + 1):
        a = j + ell
        num = (2*a - 1) * (2*a - 2) * (s - ell + 1)
        den = ell * (2*j + ell - 1) * a*a
        term, rem = divmod(term * num, den)
        assert rem == 0
        total += -term if ell % 2 else term
    assert total > 0
    return total

scale = 10**12
samples = {151, 200, 400, 800, 1200, 1500, 2000, 4000, 8000, 16000, 32000}
sizes = sorted(set(range(151, 1201)) | samples)
wins = [0, 0, 0]
negative = zero = nondecreasing = scaled_not_below = 0
rounding_misses = []
previous = None
best = None

for n in sizes:
    lo, nearest = candidates(n)
    v = [V(n, j) for j in range(lo - 1, lo + 3)]
    d = [v[i]**2 for i in (1, 2)]
    G = [d[0] - v[0]*v[2], d[1] - v[1]*v[3]]
    for i, gap in enumerate(G):
        negative += gap < 0
        zero += gap == 0
        if gap <= 0:
            print("nonpositive: n,k,Pleft,Pcenter,Pright,G", n, lo+i, *v[i:i+3], gap)
    diff = G[0]*d[1] - G[1]*d[0]
    t = int(diff > 0)
    wins[2 if diff == 0 else t] += 1
    k, u, w = lo+t, G[t], d[t]
    if diff != 0 and k != nearest:
        rounding_misses.append((n, k, nearest))
    if previous is not None:
        nondecreasing += u*previous[1] >= previous[0]*w
    previous = u, w
    if best is None or u*best[1] < best[0]*w:
        best = u, w, n, k
    h = n*u - 3*w
    scaled_not_below += h >= 0 and h*h >= 8*w*w
    if n in samples:
        print("n, floor, winner, floor(10^12*n*g_floor), floor(10^12*n*g_ceil):",
              n, lo, k, *(scale*n*x//y for x,y in zip(G,d)), flush=True)
    if n == 151:
        print("n=151 exact integer gaps (floor,ceil):", *G)

u, w, n, k = best
print("sizes, candidates, negative gaps, zero gaps:", len(sizes), 2*len(sizes), negative, zero)
print("floor wins, ceiling wins, ties:", *wins)
print("nearest-integer mismatches (n,winner,nearest):", rounding_misses)
print("successive nondecreases of winning g:", nondecreasing)
print("winning n*g >= 3+2*sqrt(2):", scaled_not_below)
print("smallest tested g: n,k,floor(10^12*g):", n, k, scale*u//w)
```
