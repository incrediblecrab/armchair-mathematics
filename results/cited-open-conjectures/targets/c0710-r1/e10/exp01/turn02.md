```python
from math import gcd, isqrt
from collections import Counter
import numpy as np

# Replay at N=57. For each of two disjoint pairs let g,h be its square
# gap in units of G. Choose a positive sum or difference divisible by D
# in each pair. Write those two factors as p*L,r*L with gcd(p,r)=1:
# L is a multiple of D, so T=L^2/G >= 1 is rational.
# The two endpoint squares of the first pair, in units of G, are
# (p^2*T + g^2/(p^2*T) +/- 2*g)/4; likewise for (r,h).
W = 56
g, h, k = np.array([
    (g, h, k)
    for g in range(1, W+1) for h in range(1, W+1)
    for k in range(g-W, W-h+1)
    if k not in (0, g, -h, g-h)
], dtype=np.int64).T.copy()
# Relative indices 0,g,k,k+h are distinct and fit in a window.
delta = g-h-2*k
assert np.max(np.abs(delta)) <= 2*W

starts = {}
solutions = Counter()

def record(p, g, h, k, A, B):
    # T=A/B. Ratios relative to the upper endpoint of the first pair
    # suffice even when one of the four roots is zero.
    assert A >= B > 0
    f = gcd(A, B)
    A, B = A//f, B//f
    u, v = (p*p*A+g*B)**2, 4*p*p*A*B
    f = gcd(u, v)
    u, v = u//f, v//f
    # Upper endpoint / G = u/v. Make its root u and its step u*v:
    # this rescales by a nonzero rational square, preserving square hits.
    for j in (-g, k-g, k+h-g):
        value = u*(u+j*v)
        assert value >= 0 and isqrt(value)**2 == value
    first = max(0, k+h-g)
    last = W+min(-g, k-g)
    assert 0 <= first <= last <= W
    key = u, v
    starts[key] = starts.get(key, 0) | (((1 << (last-first+1))-1) << first)

# If the chosen factors coincide then p=r=1, with no bound needed on L.
# Equal gaps would determine the same two roots, contrary to disjointness.
# Swap the pairs if necessary to put g>h.
num, den = g*g-h*h, 2*delta
ok = (g > h) & (den > 0) & (num >= den)
for args in zip(*(x[ok].tolist() for x in (g,h,k,num,den))):
    record(1, *args)
solutions["equal factors"] = int(np.count_nonzero(ok))

# Otherwise put p>r. Subtracting pair centers gives
# (p^2-r^2)*T + (g^2/p^2-h^2/r^2)/T = 2*delta.
# Hence p^2-r^2 <= 224 + 3136/r^2. Since p>=r+1, r>=113
# is impossible. This bound does not require a separate diameter case.
ratio_count = 0
for r in range(1, 113):
    for p in range(r+1, isqrt(r*r+4*W+W*W//(r*r))+1):
        if gcd(p,r) != 1:
            continue
        ratio_count += 1
        a, pr = p*p-r*r, p*r
        # The quadratic in pr*T has leading coefficient a, middle
        # coefficient -2*z, and constant (r*g)^2-(p*h)^2.
        z = delta*pr
        assert (2*W*pr)**2 + a*(p*W)**2 < 2**62
        disc = z*z-a*((r*g)**2-(p*h)**2)
        nonneg = np.maximum(disc, 0)
        t = np.sqrt(nonneg).astype(np.int64)
        # Exact bracket check for every integer square root used.
        assert np.all(t*t <= nonneg) and np.all(nonneg < (t+1)*(t+1))
        square = (t*t == disc)
        den = a*pr
        for sign in (1, -1):
            num = z+sign*t
            ok = square & (num >= den)
            if sign == -1:
                ok &= (t != 0)
            for gi, hi, ki, ni in zip(*(x[ok].tolist() for x in (g,h,k,num))):
                record(p, gi, hi, ki, ni, den)
            solutions["unequal factors"] += int(np.count_nonzero(ok))

hist = Counter()
best, witness = -1, None
window = (1 << (W+1))-1
for (u,v), options in starts.items():
    hits = 0
    for j in range(-W, W+1):
        x = u*(u+j*v)
        if x >= 0 and isqrt(x)**2 == x:
            hits |= 1 << (j+W)
    while options:
        bit = options & -options
        options -= bit
        pos = bit.bit_length()-1
        count = ((hits >> pos) & window).bit_count()
        hist[count] += 1
        if count >= best:
            q, a0 = u*v, u*(u+(pos-W)*v)
            key = q, abs(a0), a0
            if count > best or key < witness:
                best, witness = count, key

q, _, a0 = witness
idx = [j for j in range(W+1) if a0+j*q >= 0 and isqrt(a0+j*q)**2 == a0+j*q]
assert len(idx) == best
scale = gcd(*(isqrt(a0+j*q) for j in idx))**2
if a0 % scale == q % scale == 0:
    a0, q = a0//scale, q//scale
assert idx == [j for j in range(W+1) if a0+j*q >= 0 and isqrt(a0+j*q)**2 == a0+j*q]
print("ordered gap/offset triples:", len(g), "unequal coprime factor ratios:", ratio_count)
print("rational solutions:", dict(solutions), "distinct upper-anchor ratios:", len(starts))
print("57-term windows counted by (upper-anchor ratio, start offset):", sum(hist.values()))
print("exact square-count histogram:", sorted(hist.items()))
print("maximum:", best, "witness (N,q,a):", (W+1,q,a0), "indices:", idx)
```
