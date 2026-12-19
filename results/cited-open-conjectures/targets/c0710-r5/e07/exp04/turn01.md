```python
from fractions import Fraction as F
from collections import Counter
from math import isqrt
import sys

sys.set_int_max_str_digits(0)
targets = {57: 13, 70: 14, 77: 15, 92: 16}
benchmark = {
    N: sum(isqrt(1 + 24*t)**2 == 1 + 24*t for t in range(N))
    for N in targets
}
assert all(benchmark[N] == m - 1 for N, m in targets.items())
print("Benchmark counts:", benchmark, flush=True)

def neg(P):
    return None if P is None else (P[0], -P[1])

def add(P, Q, a2, a4):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u:
        if y == -v:
            return None
        assert y == v
        slope = (3*x*x + 2*a2*x + a4) / (2*y)
    else:
        slope = (v-y) / (u-x)
    z = slope*slope - a2 - x - u
    return z, slope*(x-z) - y

sieves = [(p, {t*t % p for t in range(p)}) for p in (64, 63, 65, 11, 17)]
def square_root(v):
    if v < 0 or any(v % p not in residues for p, residues in sieves):
        return None
    r = isqrt(v)
    return r if r*r == v else None

third = (44 + F(660*120, 49), F(660*23*37*43, 343))
families = [
    ((1, 7, 8), (F(7), F(56)), (F(1), F(10))),
    ((1, 2, 4), (F(2), F(8)), (F(2), F(8))),
    ((4, 11, 15), third, third),
]
global_D = set()
witnesses = {}
L = max(targets)

for (i, j, k), R, T in families:
    A, C = i*(k-j), j*(k-i)
    a2, a4 = A+C, A*C
    for x, y in (R, T):
        assert y*y == x*(x+A)*(x+C)
    step = add(T, T, a2, a4)
    points = {0: R}
    for t in range(1, 33):
        points[t] = add(points[t-1], step, a2, a4)
        points[-t] = (neg(points[t-1]) if R == T else
                      add(points[1-t], neg(step), a2, a4))

    status = Counter()
    retained = {}
    for n in range(-32, 33):
        P = points[n]
        if P is None:
            status["pole"] += 1
            continue
        D = (P[0] - i*j) / (i*j*k)
        if not D:
            status["zero"] += 1
        elif abs(D.numerator) <= 1_000_000:
            status["small_nonzero"] += 1
        else:
            status["retained_n"] += 1
            retained.setdefault(D, n)
    assert sum(status.values()) == 65

    hist = {N: Counter() for N in targets}
    for D, n in retained.items():
        q, B = D.numerator, D.denominator
        global_D.add(D)
        assert isqrt(B)**2 == B
        hits = {}
        for t in range(k + 1 - L, L):
            r = square_root(B + t*q)
            if r is not None:
                hits[t] = r
        assert all(t in hits for t in (0, i, j, k))
        for N, m in targets.items():
            for s in range(k + 1 - N, 1):
                count = sum(s <= t < s+N for t in hits)
                hist[N][count] += 1
                if count >= m and N not in witnesses:
                    a = B + s*q
                    pairs = sorted((t-s, r) for t, r in hits.items() if s <= t < s+N)
                    direct = [(d, isqrt(a+d*q)) for d in range(N)
                              if a+d*q >= 0 and isqrt(a+d*q)**2 == a+d*q]
                    assert pairs == direct and len(pairs) > benchmark[N]
                    witnesses[N] = ((0, i, j, k), n, s, (N, q, a), pairs)
            assert sum(hist[N].values()) % (N-k) == 0
    assert all(sum(hist[N].values()) == len(retained)*(N-k) for N in targets)
    print("shape", (0, i, j, k), "parameter counts", dict(status),
          "distinct retained D", len(retained), flush=True)
    print("square count -> number of windows, by N:",
          {N: dict(sorted(h.items())) for N, h in hist.items()}, flush=True)

print("Distinct retained signed D across families:", len(global_D))
print("Winning certificates (shape, n, s, (N,q,a), index/root pairs):", witnesses)
```
