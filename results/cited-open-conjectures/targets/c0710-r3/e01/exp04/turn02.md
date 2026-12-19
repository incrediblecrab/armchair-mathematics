```python
from itertools import islice
from math import gcd, isqrt, prod
from collections import Counter
from sympy import primerange

def parameters(r):
    m = 1 << r
    k = m - 1
    X = m*m*r*r
    while True:
        for j in range(k):
            lo = X + (j*X+k-1)//k
            hi = X + ((j+1)*X+k-1)//k
            ps = tuple(map(int, islice(primerange(lo, hi), k)))
            if len(ps) == k:
                return X, j, ps
        X *= 2

def row_gaps(x, y, q, ps):
    # The Walsh transform simultaneously evaluates all signed CRT sums.
    z = [0]
    for p in ps:
        u = q//p
        z.append(u * ((x % p)*pow(u, -1, p) % p))
    stride = 1
    while stride < len(z):
        for i in range(0, len(z), 2*stride):
            for t in range(i, i+stride):
                a, b = z[t], z[t+stride]
                z[t], z[t+stride] = a+b, a-b
        stride *= 2
    offsets = [(s-x) % q for s in z]
    H = y-x
    assert offsets[:2] == [0, H] and len(set(offsets)) == len(z)
    other = min(range(2, len(z)), key=offsets.__getitem__)
    T = offsets[other]
    assert T > H
    e = (T//H).bit_length()-1
    assert (H << e) <= T < (H << (e+1))
    return other, e

def sieve_masks(q, W):
    masks = []
    for P in [64, 63, 65, 11] + list(map(int, primerange(17, 256))):
        assert gcd(q, P) == 1
        qr = {j*j % P for j in range(P)}
        mask = sum(1 << t for t in range(P) if (q % P)*t % P in qr)
        nbits = P
        while nbits < W+P:
            mask |= mask << nbits
            nbits *= 2
        masks.append((P, pow(q, -1, P), mask & ((1 << (W+P))-1)))
    return masks

for r in range(3, 12):
    m = 1 << r
    X, j, ps = parameters(r)
    q = prod(ps)
    c = m-1
    h = m//2
    b = h*(3*h-1)//2
    d = (b-1)//c
    d -= 1 - d%2
    W = c*d
    masks = sieve_masks(q, W) if r >= 9 else []
    interior = (1 << W)-2
    hist = Counter()
    residual_tests = 0
    for w in (range(1, m) if r >= 9 else (1,)):
        A = prod(p for v,p in enumerate(ps, 1) if not ((v&w).bit_count() & 1))
        D = q//A
        x, y = (d*D-c*A)//2, (d*D+c*A)//2
        a = x*x
        assert x > 0 and y*y-a == q*W and gcd(x, q) == 1
        if w == 1:
            other, e = row_gaps(x, y, q, ps)
        if r < 9:
            continue
        live = interior
        for P, inv, mask in masks:
            live &= mask >> ((a % P)*inv % P)
            if not live:
                break
        hits = [0, W]
        while live:
            bit = live & -live
            n = bit.bit_length()-1
            u = a + n*q
            residual_tests += 1
            if isqrt(u)**2 == u:
                hits.append(n)
            live ^= bit
        hist[len(hits)] += 1
        if len(hits) > 2:
            print("extra squares", r, w, sorted(hits), flush=True)
    s = isqrt(1+24*W)
    B = (s+5)//6 + (s+1)//6
    print(f"r={r} X={X} bin={j} N={W+1} baseline={B} "
          f"nearest_other_row_at_seed_1={other} floor_log2_offset_over_width={e} "
          f"full_count_hist={dict(hist)} residual_isqrts={residual_tests}", flush=True)
```
