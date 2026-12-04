```python
from math import isqrt

primes = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
ks = range(1, 2050, 2)
targets = {}
for N in (57, 222):
    benchmark = sum(isqrt(1 + 24*i)**2 == 1 + 24*i for i in range(N))
    targets[N] = benchmark + 1
print("strict-win thresholds:", targets)
assert targets == {57: 13, 222: 25}

def add(P, Q, A, B, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    X, Y = Q
    if x == X:
        if (y + Y) % p == 0:
            return None
        m = (3*x*x + 2*A*x + B) * pow(2*y, -1, p) % p
    else:
        m = (Y-y) * pow(X-x, -1, p) % p
    z = (m*m - A - x - X) % p
    return z, (m*(x-z) - y) % p

for name, cs, control in (("E1", (8, 4, 2), (120, 49)),
                          ("E2", (21, 7, 3), (120, 1))):
    c, e, f = cs
    A, B = sum(cs), c*e + c*f + e*f
    seed = (0, 1, c//e, c//f)
    d = max(seed)
    lo, hi = d-221, 221
    full = (1 << (hi-lo+1)) - 1
    common = [full for k in ks]
    seedmask = sum(1 << (n-lo) for n in seed)
    windows = {N: [((1 << N)-1) << (s-lo) for s in range(d-N+1, 1)]
               for N in targets}

    for p in primes:
        if c*(c-e)*(c-f)*(e-f) % p == 0:
            continue
        qr = {j*j % p for j in range(p)}
        masks = [sum(1 << (n-lo) for n in range(lo, hi+1)
                     if (1+n*t) % p in qr) for t in range(p)]
        P = (0, c % p)
        step = add(P, P, A, B, p)
        for i, k in enumerate(ks):
            slope = None if P is None else P[0]*pow(c, -1, p) % p
            if k == 3:
                u, v = control
                expected = None if v % p == 0 else u*pow(v, -1, p) % p
                assert slope == expected, (name, p, slope, expected)
            common[i] &= full if slope is None else masks[slope]
            assert common[i] & seedmask == seedmask
            P = add(P, step, A, B, p)

        if p in (13, 23, 37, 47):
            for N, target in targets.items():
                scores = [max((mask & w).bit_count() for w in windows[N])
                          for mask in common]
                survivors = [k for k, score in zip(ks, scores) if score >= target]
                print(name, "through p =", p, "N =", N, "survivors =", len(survivors))
                if p == 47:
                    print("  k:", survivors)
                    print("  k=3 modular upper bound:", scores[1])
```
