```python
from math import comb
from itertools import combinations
from functools import cache

@cache
def euler(j):
    if j == 0:
        return (1,)
    p = euler(j - 1)
    return tuple((k + 1) * (p[k] if k < len(p) else 0)
                 + (j - k) * (p[k - 1] if k else 0) for k in range(j))

@cache
def uniform(r, n):
    p = [comb(n - 1, r - 1)] + [0] * (r - 1)
    for j in range(r - 1):
        w = comb(n, j) * comb(n - j - 1, r - j - 1)
        for i, c in enumerate(euler(j)):
            for k in range(1, r - j):
                p[i + k] += w * c
    return tuple(p)

def expand(r, g):
    p = [0] * r
    for i, c in enumerate(g):
        for k in range(r - 2*i):
            p[i + k] += c * comb(r - 1 - 2*i, k)
    return tuple(p)

def gamma(r, p):
    b = p[1] - (r - 1)*p[0]
    g = (p[0], b, p[2] - comb(r - 1, 2)*p[0] - (r - 3)*b)
    assert expand(r, g) == p
    return g

@cache
def flags(s, ranks):
    w = 1
    for j in reversed(ranks):
        w *= comb(s, j)
        s = j
    return w

def flag_gamma(r, n, h, m):
    ordinary = comb(n, r - 1) - comb(h, r - 1) - r*m
    assert ordinary >= 0
    f = []
    for mask in range(1 << (r - 1)):
        low = tuple(j for j in range(1, r - 1) if mask & (1 << (j - 1)))
        if mask & (1 << (r - 2)):
            f.append(ordinary*flags(r - 1, low) + flags(h, low) + m*flags(r, low))
        else:
            f.append(flags(n, low))
    for j in range(r - 1):
        bit = 1 << j
        for mask in range(len(f)):
            if mask & bit:
                f[mask] -= f[mask ^ bit]
    full = len(f) - 1
    return tuple(sum(f[full ^ s] for s in range(1 << (r - 2))
                     if not (s & (s << 1)) and s.bit_count() == k)
                 for k in range(3))

def residue_counts(r, n):
    dp = [[0]*n for _ in range(r + 1)]
    dp[0][0] = 1
    prefix = {}
    for x in range(n):
        for j in range(min(r, x + 1), 0, -1):
            for a, v in enumerate(dp[j - 1]):
                dp[j][(a + x) % n] += v
        if r < x + 1 < n:
            prefix[x + 1] = dp[r][:], dp[r - 1][:]
    for h, (inside, almost) in prefix.items():
        counts = [dp[r][a] - inside[a] - sum(almost[(a - x) % n] for x in range(h, n))
                  for a in range(n)]
        assert min(counts) >= 0
        assert sum(counts) == comb(n, r) - comb(h, r) - (n - h)*comb(h, r - 1)
        if n <= 11:
            brute = [0]*n
            for S in combinations(range(n), r):
                if S[r - 2] >= h:
                    brute[sum(S) % n] += 1
            assert brute == counts
        yield h, counts

def disc(g):
    return g[1]**2 - 4*g[0]*g[2]

for r in (5, 6):
    C = gamma(r, uniform(r, r))
    A = disc(C)
    pairs = merged = labelled = nontrivial = decreasing = 0
    best = best_positive_m = None
    largest = (0,)
    for n in range(r + 2, 41):
        for h, counts in residue_counts(r, n):
            cap = max(counts)
            a = counts.index(cap)
            largest = max(largest, (cap, n, h, a))
            pairs += 1
            merged += cap + 1
            labelled += sum(counts) + n
            base = gamma(r, tuple(u - v for u, v in zip(uniform(r, n), uniform(r, h))))
            def g(m):
                return tuple(v - m*c for v, c in zip(base, C))
            for m in {0, cap}:
                assert flag_gamma(r, n, h, m) == g(m) and min(g(m)) > 0
            B = disc(g(1)) - disc(base) - A
            if cap:
                nontrivial += 1
                decreasing += max(A + B, A*(2*cap - 1) + B) < 0
            for lo in (0, 1):
                if lo > cap:
                    continue
                candidates = {lo, cap}
                if A > 0:
                    k = (-B) // (2*A)
                    candidates.update(v for v in (k, k + 1) if lo <= v <= cap)
                d, m = min((disc(g(i)), i) for i in candidates)
                row = (d, (r, n, h, a, m), g(m), expand(r, g(m)))
                if lo == 0 and (best is None or row < best):
                    best = row
                if lo == 1 and (best_positive_m is None or row < best_positive_m):
                    best_positive_m = row
    print("rank", r, "U_r gamma", C, "quadratic leading coefficient", A)
    print("(n,h) pairs", pairs, "(n,h,m) triples", merged, "(n,h,a,m) tuples", labelled)
    print("pairs admitting m>0", nontrivial, "strictly decreasing Delta", decreasing)
    print("largest (cap,n,h,a)", largest)
    print("minimum (Delta, parameters, gamma, H ascending)", best)
    print("minimum restricted to m>0", best_positive_m)
```
