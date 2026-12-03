```python
from functools import lru_cache
from itertools import combinations
from math import comb

def profiles(k, slots=5):
    if slots == 1:
        yield (k,)
    else:
        for a in range(k + 1):
            for tail in profiles(k - a, slots - 1):
                yield (a,) + tail

def packing_width(D):
    # Every partial assignment injects into unrestricted arrays by zero extension.
    u = [1] + [0] * D
    for i in range(1, D + 1):
        for _ in range(3 if i % 2 else 4):
            for d in range(i, D + 1):
                u[d] += u[d - i]
    return max(u).bit_length()

@lru_cache(None)
def advance(state, j, f):
    if j == 6:
        return state[:6]  # H_7 is checked but is never a predecessor.
    h = state[j] + f
    return state[:j] + (h,) + tuple(max(h, b) for b in state[j + 1:])

def array_counts(profile, D, width):
    k = sum(profile)
    a, b, c, d, e = profile
    boundary = (a, b, 0, c, 0, d, e)
    mask = (1 << (width * (D + 1))) - 1
    dp = {(): 1}
    for t in range((D + 12) // 2 + 1):
        rows = min(7, 2 * t + 2)  # Only vertices with i >= -1 exist.
        dp = {(0,) + h + (0,) * (rows - 1 - len(h)): p for h, p in dp.items()}
        for j in range(rows):
            i = 2 * t - j
            options = []
            for base in range(k + 1):
                if i <= 0:
                    f = boundary[j]
                    choices = [(f, 0)] if base + f <= k else []
                elif i > D:
                    choices = [(0, 0)]
                else:
                    choices = [(f, width * i * f)
                               for f in range(min(k - base, D // i) + 1)]
                options.append(choices)
            nxt = {}
            for s, p in dp.items():
                # s[:j] holds new H values. Each remaining old predecessor
                # is already maximized against the current same-diagonal H.
                for f, shift in options[s[j]]:
                    q = ((p << shift) & mask) if shift else p
                    if q:
                        key = advance(s, j, f)
                        nxt[key] = nxt.get(key, 0) + q
            dp = nxt
    # Six steps suffice to finish any path that touches a size <= D.
    assert set(dp) == {(0,) * 6}
    packed = next(iter(dp.values()))
    digit = (1 << width) - 1
    return [(packed >> (width * r)) & digit for r in range(D + 1)]

def product_counts(profile, D):
    M = 2 * sum(profile) + 8
    lam = [0] + [sum(profile[i:]) for i in range(1, 5)]
    p = [1] + [0] * D

    def numerator(r):
        for d in range(D, r - 1, -1):
            p[d] -= p[d - r]

    for r in range(1, D + 1):
        for _ in range(3 + int(r % 2 == 0)):
            for d in range(r, D + 1):
                p[d] += p[d - r]
    for r in range(M, D + 1, M):
        for _ in range(4):
            numerator(r)
    for i, j in combinations(range(1, 5), 2):
        for a in (lam[i] - lam[j] - i + j, lam[i] + lam[j] + 9 - i - j):
            assert 0 < a < M
            for start in (a, M - a):  # Both factors count even if a = M/2.
                for r in range(start, D + 1, M):
                    numerator(r)
    return p

def euler_exponents(f):
    assert f[0] == 1
    D = len(f) - 1
    g, e = [0] * (D + 1), [0] * (D + 1)
    for m in range(1, D + 1):
        g[m] = m * f[m] - sum(g[j] * f[m - j] for j in range(1, m))
        proper = sum(j * e[j] for j in range(1, m) if m % j == 0)
        e[m], remainder = divmod(g[m] - proper, m)
        assert remainder == 0
    return e

def run():
    totals = [0, 0, 0, 0]
    for k in range(1, 6):
        M = 2 * k + 8
        D = 3 * M
        width = packing_width(D)
        reps = [p for p in profiles(k) if p <= p[::-1]]
        asym = sum(p != p[::-1] for p in reps)
        assert len(reps) + asym == comb(k + 4, 4)
        collision = set()
        if k >= 3:
            for p in ((k - 2, 1, 0, 0, 1), (k - 3, 3, 0, 0, 0)):
                collision.add(min(p, p[::-1]))
        for p in reps:
            f = array_counts(p, D, width)
            rhs = product_counts(p, D)
            assert rhs == product_counts(p[::-1], D)
            e = euler_exponents(f)
            bad = next((r for r in range(D + 1) if f[r] != rhs[r]), None)
            nonperiod = next((r for r in range(1, 2 * M + 1)
                              if e[r] != e[r + M]), None)
            if bad is not None or nonperiod is not None:
                print("FIRST CANDIDATE", p, "M", M,
                      "coefficient (degree,array,product)",
                      None if bad is None else (bad, f[bad], rhs[bad]),
                      "period (r,e_r,e_{r+M})",
                      None if nonperiod is None else (nonperiod, e[nonperiod], e[nonperiod + M]),
                      flush=True)
                return
            if p in collision or p == (0, 1, 2, 0, 2):
                print("sample", p, "coefficients at M,2M,3M",
                      (f[M], f[2 * M], f[3 * M]), "Euler block", e[1:M + 1],
                      flush=True)
        counts = [len(reps), asym, len(reps) * (D + 1), len(reps) * 2 * M]
        totals = [a + b for a, b in zip(totals, counts)]
        print("PASS k,M,D =", (k, M, D),
              "representatives,asymmetric,coefficient checks,period checks =", counts,
              flush=True)
    print("ALL PASS; totals:", totals)

run()
```
