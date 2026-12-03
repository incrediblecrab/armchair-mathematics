```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, lcm

n = 8
parts = sorted(
    (tuple(k for k in range(n, 0, -1) if m & (1 << (k-1)))
     for m in range(1 << n)), key=lambda p: (sum(p), p))
idx = {p: i for i, p in enumerate(parts)}
cells = [(r, c) for r in range(1, n+1) for c in range(r, n+1)]
bit = {x: 1 << i for i, x in enumerate(cells)}
D = [sum(bit[r, c] for r, k in enumerate(p, 1) for c in range(r, r+k))
     for p in parts]
size = [x.bit_count() for x in D]
H = len(cells)
L = lcm(*range(1, H+1))
N = len(parts)
assert (N, H, len(set(D))) == (256, 36, 256)
pred = [[a for a in range(b) if D[a] & ~D[b] == 0] for b in range(N)]
neighbors = [sum(bit.get(y, 0) for y in ((r-1,c), (r+1,c), (r,c-1), (r,c+1)))
             for r,c in cells]

def connected(S):
    reached = frontier = S & -S
    while frontier:
        v = frontier & -frontier
        frontier ^= v
        new = neighbors[v.bit_length()-1] & S & ~reached
        reached |= new
        frontier |= new
    return reached == S

def descent_check(a, b, C, linear):
    X = [x for x in cells if bit[x] & (D[b] ^ D[a])]
    d = len(X)
    required = [sum(1 << h for h, (u,v) in enumerate(X)
                    if (u == r and v < c) or (v == c and u < r))
                for r,c in X]
    @cache
    def suffix(used, last):
        k = d - used.bit_count()
        if not k:
            return (1,)
        out = [0] * (k+1)
        for h, req in enumerate(required):
            flag = 1 << h
            if used & flag or req & ~used:
                continue
            shift = int(h < last)
            for j, count in enumerate(suffix(used | flag, h)):
                out[j+shift] += count
        return tuple(out)
    e = suffix(0, -1)[:d]
    assert sum(Fraction((-1)**j * v, d*comb(d-1,j)) for j,v in enumerate(e)) == linear
    for t in range(d+1):
        assert (sum(v * comb(t,j) for j,v in enumerate(C, 1))
                == sum(v * comb(t+d-1-j, d) for j,v in enumerate(e)))
    print("mu, lambda:", parts[a], parts[b], "cells:", d)
    print("C_1 through C_d:", C)
    print("row-major descent counts e_0 through e_(d-1):", e)
    print("linear coefficient:", linear, "scaled integer:", linear*L)

seed = idx[(4,2)], idx[(8,6,5,3,2)]
stats = Counter()
least_positive = None
negative = None
print("LCM:", L)
for a in [seed[0]] + [i for i in range(N) if i != seed[0]]:
    upper = [b for b in range(N) if D[a] & ~D[b] == 0]
    upper_set = set(upper)
    local_pred = {b: [c for c in pred[b] if c in upper_set] for b in upper}
    prev = [int(i == a) for i in range(N)]
    history = []
    scaled = [0] * N
    for j in range(1, H-size[a]+1):
        nxt = [0] * N
        factor = (1 if j % 2 else -1) * (L // j)
        for b in upper:
            if size[b]-size[a] >= j:
                nxt[b] = sum(prev[c] for c in local_pred[b])
                scaled[b] += factor * nxt[b]
        history.append(nxt)
        prev = nxt
    for b in upper:
        if a == b:
            continue
        d = size[b]-size[a]
        s = scaled[b]
        sign = (s > 0) - (s < 0)
        stats[connected(D[b] ^ D[a]), sign] += 1
        if s > 0 and (least_positive is None or s < least_positive[0]):
            least_positive = s, a, b
        if s < 0 and (negative is None or (d,s) < negative[:2]):
            negative = d, s, a, b, [v[b] for v in history[:d]]
        if (a,b) == seed:
            descent_check(a, b, [v[b] for v in history[:d]], Fraction(s,L))

assert sum(stats.values()) == sum(map(len, pred))
print("proper intervals:", sum(stats.values()), "diagonal intervals:", N)
for conn in (True, False):
    print("connected" if conn else "disconnected",
          {name: stats[conn, sg] for sg,name in [(-1,"negative"), (0,"zero"), (1,"positive")]})
if least_positive:
    s,a,b = least_positive
    print("smallest positive linear coefficient:", Fraction(s,L), "mu, lambda:", parts[a], parts[b])
if negative:
    _,s,a,b,C = negative
    print("Minimum-cell negative witness:")
    descent_check(a, b, C, Fraction(s,L))
else:
    print("log Z is entrywise nonnegative; exp(t log Z) certifies all coefficients on all intervals.")
```
