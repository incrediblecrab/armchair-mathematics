```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, factorial, prod

@cache
def shapes(m, lo=1):
    if not m:
        return ((),)
    return tuple((a,) + tail for a in range(lo, m + 1)
                 for tail in shapes(m - a, a))

@cache
def refinements(y):
    # Counts of lower partition shapes for one fixed upper partition.
    if not y:
        return {(): 1}
    out = Counter()
    m = y[-1]
    for p in shapes(m):
        den = (prod(factorial(a) for a in p)
               * prod(factorial(k) for k in Counter(p).values()))
        ways = factorial(m) // den
        for q, count in refinements(y[:-1]).items():
            out[tuple(sorted(p + q))] += ways * count
    return dict(out)

@cache
def direct(r, merges):
    n, L = r + 2, r - 1
    top = (n,)
    N = {p: m for p, m in refinements(top).items() if len(p) >= 3}
    for size, count in merges:
        cut = (size, n - size)
        N[cut] = count
        for p, m in refinements(cut).items():
            if len(p) == 3:
                N[p] -= count * m
    assert min(N.values()) >= 0
    N[top] = 1

    def rank(p):
        return r if p == top else min(n - len(p), L)

    types = sorted((p for p in N if N[p]), key=lambda p: (rank(p), p))
    assert types[0] == (1,) * n
    # Lower-count zeta matrix Z[i,j] counts flats of type i below one
    # fixed flat of type j. This aggregation preserves convolution.
    # A=(Z^rev)^sgn, B=Z^sgn, K=A^{-1}B by the characteristic definition.
    # Thus H*=C^{-1}A, C=(B-xA)/(1-x), C[i,j]=Z[i,j](-1)^d(1+...+x^d).
    F, H = [], [0] * (r + 1)
    for j, y in enumerate(types):
        k = rank(y)
        lower = N if y == top else refinements(y)
        f = [int(j == 0)] + [0] * k
        for i, p in enumerate(types[:j]):
            d = k - rank(p)
            mult = lower.get(p, 0)
            if d <= 0 or not mult:
                continue
            weight = (-1)**d * mult
            for a, coeff in enumerate(F[i]):
                v = weight * coeff
                for b in range(d + 1):
                    f[a + b] -= v
                if y == top:
                    H[a + d] += v
        F.append(f)
    H = [a + b for a, b in zip(H, F[-1])]
    assert H.pop() == 0 and H == H[::-1]
    rem, g = H.copy(), []
    for j in range(L // 2 + 1):
        v = rem[j]
        g.append(v)
        for k in range(L - 2*j + 1):
            rem[j + k] -= v * comb(L - 2*j, k)
    assert not any(rem)
    return tuple(g), tuple(H)

for r, points in [(7, [(1, 3), (1, 1)]), (9, [(1, 9), (1, 2), (1, 1)])]:
    n, d = r + 2, (r - 1) // 2
    sizes = range(2, n // 2 + 1)
    base = direct(r, ())[0]
    delta = {s: tuple(v - b for v, b in zip(direct(r, ((s, 1),))[0], base))
             for s in sizes}
    corners = {}
    for s, t in combinations(sizes, 2):
        U, V = comb(n - 3, s - 2), comb(n - 3, t - 1)
        for u in (0, U):
            for v in (0, V):
                merges = tuple((k, m) for k, m in ((s, u), (t, v)) if m)
                g, H = direct(r, merges)
                assert g == tuple(b + u*a + v*c for b, a, c in zip(base, delta[s], delta[t]))
                corners[merges] = g
    margins = [
        min((-1)**i * sum(c * (-p)**j * q**(d-j) for j, c in enumerate(g))
            for g in corners.values())
        for i, (p, q) in enumerate(points, 1)
    ]
    assert min(margins) > 0
    print("rank", r, "direct kernel base", base, "deltas", delta)
    print("distinct parameter corners", len(corners), "signed separator minima", margins)
    s, t = n // 2 - 1, n // 2
    witness = ((s, comb(n - 3, s - 2)), (t, comb(n - 3, t - 1)))
    print("maximal mixed corner", witness, "direct (Gamma, H*) ascending:", direct(r, witness))
```
