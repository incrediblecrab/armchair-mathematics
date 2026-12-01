```python
from math import comb
from functools import cache
from collections import Counter
from itertools import permutations

@cache
def chains(n, mask):
    count = 1
    while mask:
        k = mask.bit_length()
        count *= comb(n, k)
        n = k
        mask ^= 1 << (k - 1)
    return count

def gamma(r, flags):
    d = r - 1
    beta = list(flags)
    for i in range(d):
        bit = 1 << i
        for mask in range(1 << d):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    full = (1 << d) - 1
    g = [0] * (1 + d // 2)
    for s in range(1 << (d - 1)):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[full ^ s]
    return tuple(g)

@cache
def uniform(r, n):
    return gamma(r, [chains(n, u) for u in range(1 << (r - 1))])

@cache
def change(r, h):
    d = r - 1
    top = 1 << (d - 1)
    flags = [chains(h, u ^ top) - comb(h, d) * chains(d, u ^ top)
             if u & top else 0 for u in range(1 << d)]
    return gamma(r, flags)

def expand_H(r, g):
    return tuple(sum(v * comb(r - 1 - 2*i, j - i)
                     for i, v in enumerate(g) if i <= j <= r - 1 - i)
                 for j in range(r))

for r in (5, 6):
    eulerian = Counter(sum(a > b for a, b in zip(p, p[1:]))
                       for p in permutations(range(r)))
    assert expand_H(r, uniform(r, r)) == tuple(eulerian[j] for j in range(r))

def disc(g):
    a, b, c = g
    return b*b - 4*a*c

def analyze(r, n, h, M):
    u = uniform(r, n)
    v = change(r, h)
    assert v == tuple(-x for x in uniform(r, h))
    def g(m):
        return tuple(x + m*y for x, y in zip(u, v))
    A = disc(v)
    C = disc(u)
    B = disc(g(1)) - A - C
    candidates = {0, M}
    if A > 0:
        k = -B // (2*A)
        candidates.update(m for m in (k, k+1) if 0 < m < M)
    D, m = min((A*k*k + B*k + C, k) for k in candidates)
    assert D == disc(g(m))
    if M <= 1000:
        assert (D, m) == min((disc(g(k)), k) for k in range(M+1))
    decreasing = max(B+A, B+A*(2*M-1)) < 0
    positive_coeffs = all(x > 0 for x in (*u, *g(M)))
    separates = all(16*a - 4*b + c < 0 for a,b,c in (u,g(M)))
    return D, m, g(m), decreasing, positive_coeffs, separates

primes = [7,11,13,17,19,23,29,31,37,41,43]
for r in (5, 6):
    rows = []
    stats = Counter()
    for q in primes:
        M = q**(r-1)
        for h in range(r, q+1):
            D, m, g, decreasing, pos, sep = analyze(r, h*q, h, M)
            rows.append((D, q, h, m, g))
            stats["profiles"] += 1
            stats["integer tuples"] += M+1
            stats["strictly decreasing discriminant"] += decreasing
            stats["minimum at full packing of graphs"] += m == M
            stats["positive gamma throughout"] += pos
            stats["G(-1/4)<0 throughout"] += sep
            stats["nonpositive minimum"] += D <= 0
    D,q,h,m,g = min(rows)
    print("RS rank",r,dict(stats))
    print("minimum: q,h,m =", (q,h,m), "D =",D, "gamma =",g,
          "H ascending =",expand_H(r,g))
    print("uniform gamma and per-graph change there:",
          uniform(r,h*q),change(r,h))

for r,h,n in [(5,5,11),(6,6,12),(5,7,23),(6,8,24)]:
    M, rem = divmod(comb(n,r-1), comb(h,r-1))
    assert rem == 0
    D,m,g,decreasing,pos,sep = analyze(r,n,h,M)
    print("Witt (r,h,n,M) =", (r,h,n,M), "minimizer =",m, "D =",D,
          "gamma =",g, "H ascending =",expand_H(r,g),
          "decreasing, positive, separated =", (decreasing,pos,sep))
```
