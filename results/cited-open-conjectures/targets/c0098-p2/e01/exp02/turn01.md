```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, lcm, prod
from sympy import primerange

pairs = ((0, 1), (0, 2), (1, 2))

def axis(i, t):
    return tuple(t if j == i else 0 for j in range(3))

def ratios(A, B, p):
    return {b * pow(a, -1, p) % p for a in A for b in B}

def certificate(B, p):
    S = [(0, 0, 0)] + [axis(i, a) for i in range(3) for a in B[i]]
    assert len(set(S)) == len(S) == p
    det = prod(A[0] for A in B) % p
    assert det != 0
    counts = Counter()
    for x, y in combinations(S, 2):
        v = tuple((b - a) % p for a, b in zip(x, y))
        inv = pow(next(t for t in v if t), -1, p)
        counts[tuple(t * inv % p for t in v)] += 1
    expected = {axis(i, 1) for i in range(3)}
    for i, j in pairs:
        for t in ratios(B[i], B[j], p):
            v = list(axis(i, 1))
            v[j] = -t % p
            expected.add(tuple(v))
    assert set(counts) == expected
    return det, counts

def exhaustive(p):
    n = p - 1
    classes = [[] for _ in range(n)]
    for k in range(1, n - 1):
        seen = set()
        for A in combinations(range(1, p), k):
            if A not in seen:
                orbit = {tuple(sorted(t*a % p for a in A)) for t in range(1, p)}
                classes[k].append((A, len(orbit)))
                seen.update(orbit)

    @lru_cache(None)
    def r(A, B):
        return len(ratios(A, B, p))

    hist = Counter()
    best = None
    for a in range(1, n // 3 + 1):
        for b in range(a, (n-a)//2 + 1):
            c = n-a-b
            orders = len(set(permutations((a, b, c))))
            for (A, u), (B, v), (C, w) in product(classes[a], classes[b], classes[c]):
                d = 3 + r(A, B) + r(A, C) + r(B, C)
                assert d >= p + 2 + c - a
                hist[d] += orders*u*v*w
                if p <= 7 or best is None or d < best[0]:
                    assert len(certificate((A, B, C), p)[1]) == d
                if best is None or d < best[0]:
                    best = (d, (A, B, C))
    assert hist.total() == comb(3*n, n) - 3*comb(2*n, n) + 3
    print("p, labelled triples, minimum D, minimizers, witness:",
          p, hist.total(), best[0], hist[best[0]], best[1])

for p in (5, 7, 11, 13):
    exhaustive(p)

det, counts = certificate(((1, 6),)*3, 7)
print("p=7 determinant and (normalized direction, number of unordered pairs):",
      det, sorted(counts.items()))

tested = 0
sharp = []
for p in map(int, primerange(5, 101)):
    n = p - 1
    H = {h: tuple(x for x in range(1, p) if pow(x, h, p) == 1)
         for h in range(1, n+1) if n % h == 0}
    for a, b, c in product(H, repeat=3):
        if a <= b <= c and a+b+c == n:
            d = len(certificate((H[a], H[b], H[c]), p)[1])
            assert d == 3 + lcm(a,b) + lcm(a,c) + lcm(b,c)
            tested += 1
            if d == p+2:
                sharp.append((p, a, b, c, d))
print("Subgroup triples tested:", tested, "sharp cases (p,a,b,c,D):", sharp)
```
