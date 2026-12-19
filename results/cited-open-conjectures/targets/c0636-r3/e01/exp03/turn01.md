```python
from itertools import accumulate
from math import comb, isqrt
from operator import sub

def divide_by_one_minus_qs(v, s):
    for r in range(min(s, len(v))):
        v[r::s] = list(accumulate(v[r::s]))

def gaussian_prefix(m, T):
    w = 5 * m
    g = [1]
    for j in range(1, m + 1):
        # The partial product is [w+j choose j]_q, reciprocal of degree w*j.
        d = w * j
        h = min(T, d // 2)
        g.extend([0] * (h + 1 - len(g)))
        assert len(g) == h + 1
        s = w + j
        for end in range(h + 1, s, -8192):
            start = max(s, end - 8192)
            g[start:end] = list(map(sub, g[start:end], g[start-s:end-s]))
        divide_by_one_minus_qs(g, j)
        if j < m:
            nxt = min(T, (d + w) // 2)
            if nxt > h:
                assert nxt <= d
                g.extend(reversed(g[d-nxt:d-h]))
    return g

def test(n):
    m = 5 * n
    a, b = 2*m - 1, 3*m - 1
    T = (5*m*m - 5*m + 4) // 2
    V = 5*m*m*(6*m + 1)  # 12 sigma^2
    lo = T - isqrt(V // 12)
    z = gaussian_prefix(m, T)
    for u in range(T, 1, -1):
        z[u] = z[u] - 2*z[u-1] + z[u-2]
    z[1] -= 2*z[0]
    assert z[:4] == [1, -1, 1, 0]

    def mass(positive):
        v = ([h if h > 0 else 0 for h in z] if positive else
             [-h if h < 0 else 0 for h in z])
        divide_by_one_minus_qs(v, a)
        divide_by_one_minus_qs(v, b)
        return v[lo:]

    pos, neg = mass(True), mass(False)
    # Check the adverse endpoint by independent enumeration of all shift pairs.
    p = h = 0
    for v in range(T, -1, -b):
        for u in range(v, -1, -a):
            if z[u] < 0:
                h -= z[u]
            else:
                p += z[u]
    assert (p, h) == (pos[-1], neg[-1])

    negative = zeros = 0
    worst = 0
    candidate = None
    for i, (p, h) in enumerate(zip(pos, neg)):
        if h * pos[worst] > neg[worst] * p:
            worst = i
        zeros += p == h
        if p < h:
            negative += 1
            if candidate is None:
                candidate = (n, lo+i, p, h, p-h)
    if candidate is not None:
        print("COUNTEREXAMPLE (n,k,positive,negative_magnitude,coefficient):", candidate)

    total = comb(6*m, m)
    profile = []
    for j in range(5):  # x = 0, 1/4, 1/2, 3/4, 1
        k = T - isqrt((V*j*j) // (12*16))
        p, h = pos[k-lo], neg[k-lo]
        c = p-h
        # Both entries are exact floors, not floating-point estimates.
        density = isqrt((10**6 * abs(c) * a*b)**2 * V // 12) // total
        profile.append((10**6*h//p if p else None, density if c >= 0 else -density))
    print("n, interval, negatives, zeros, worst_k, floor(worst_ratio*1e6), profile:",
          n, (lo,T), negative, zeros, lo+worst,
          10**6*neg[worst]//pos[worst] if pos[worst] else None, profile, flush=True)
    if n in (1, 61):
        print("exact center (n,k,positive,negative_magnitude,coefficient):",
              (n,T,pos[-1],neg[-1],pos[-1]-neg[-1]), flush=True)

print("profile entries: (floor(1e6*negative_mass/positive_mass), "
      "floor(1e6*coefficient*a*b*sigma/binom(6m,m)))")
for n in (1, 2, 4, 8, 16, 32, 60, 61, 64, 80):
    test(n)
```
