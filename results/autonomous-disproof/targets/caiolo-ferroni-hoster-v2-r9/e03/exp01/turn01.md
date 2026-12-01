```python
from collections import Counter, defaultdict
from functools import cache
from math import comb, factorial, gcd
from fractions import Fraction
import sympy as sp

N = 26
z = sp.Symbol("z")

@cache
def key(i, j, s, v):
    return (min(i, j), max(i, j), s, v)

@cache
def stir(n, k):
    if n == 0:
        return int(k == 0)
    if not 1 <= k <= n:
        return 0
    return k * stir(n - 1, k) + stir(n - 1, k - 1)

def partitions(a, b, t, u, prev):
    out = defaultdict(int)
    if t == u == 0:
        for i in range(a + 1):
            for j in range(b + 1):
                m = stir(a, i) * stir(b, j)
                if m:
                    out[key(i, j, 0, 0)] += m
        return out
    old = (a, b, t, u - 1) if u else (a, b, t - 1, 0)
    for (i, j, s, v), m in prev[old].items():
        if u:
            out[key(i, j, s, v + 1)] += m
            # Removing the new universal vertex can leave k isolated T vertices.
            for k in range(1, s + 1):
                out[key(i, j, s - k, v + 1)] += m * comb(s, k)
        else:
            out[key(i, j, s + 1, v)] += m
        if v:
            out[key(i, j, s, v)] += m * v
        if i:
            out[key(i - 1, j, s, v + 1)] += m * i
        if j:
            out[key(i, j - 1, s, v + 1)] += m * j
        if i and j:
            # The other disconnected remainder is one private block of each kind.
            out[key(i - 1, j - 1, s, v + 1)] += m * i * j
    return out

# Exact polynomial packing: Theorem 4.9 bounds H*(1) by 2^(n-2)
# times the number of maximal chains, at most prod_{k=2}^n binom(k,2).
bits = (factorial(N) ** 2).bit_length() + 1
X = 1 << bits
W = [(-1)**d * ((X**(d + 1) - 1) // (X - 1)) for d in range(N)]
H = {}
prev = {(0, 0, 0, 0): {(0, 0, 0, 0): 1}}

def gamma(h, n):
    d = n - 2
    coeff = [(h >> (bits * i)) & (X - 1) for i in range(d + 1)]
    assert h >> (bits * (d + 1)) == 0 and coeff == coeff[::-1]
    g = []
    for i in range(d // 2 + 1):
        g.append(coeff[i] - sum(c * comb(d - 2*j, i - j)
                                for j, c in enumerate(g)))
    assert g[0] > 0 and all(c >= 0 for c in g)
    assert all(c == sum(v * comb(d - 2*j, i - j)
                        for j, v in enumerate(g) if j <= i <= d - j)
               for i, c in enumerate(coeff))
    while g[-1] == 0:
        g.pop()
    return tuple(g)

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    c = gcd(*p)
    return [v // c for v in p]

def negrem(p, q):
    # Positive scaling of the divisor and remainder preserves Sturm signs.
    q = q if q[-1] > 0 else [-v for v in q]
    p = list(p)
    while len(p) >= len(q):
        k, a, b = len(p) - len(q), p[-1], q[-1]
        g = gcd(a, b)
        a, b = a // g, b // g
        p = [b*v for v in p]
        for j, v in enumerate(q):
            p[k+j] -= a*v
        p = primitive(p)
    return [-v for v in p]

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)), z, domain=sp.ZZ)
    Q = P.sqf_part()
    p = [int(c) for c in reversed(Q.all_coeffs())]
    chain = [p]
    if len(p) > 1:
        chain.append(primitive([i * p[i] for i in range(1, len(p))]))
        while len(chain[-1]) > 1:
            h = negrem(chain[-2], chain[-1])
            assert h
            chain.append(h)
    left = variations([p[-1] * (-1)**(len(p)-1) for p in chain])
    right = variations([p[0] for p in chain])
    return int(Q.degree()), left, right

def evalsign(g, f):
    a, b = f.numerator, f.denominator
    h, power = g[-1], 1
    for v in reversed(g[:-1]):
        power *= b
        h = a*h + v*power
    return (h > 0) - (h < 0)

def common_separators(gs):
    d = len(gs[0]) - 1
    if any(len(g) != d + 1 for g in gs):
        return None
    sep = []
    for k in range(-2*N, 13):
        for j in range(8):
            f = -Fraction((8+j) * 2**max(k, 0), 8 * 2**max(-k, 0))
            if len(sep) == max(0, d-1):
                return [str(q) for q in sep]
            want = (-1)**(len(sep)+1)
            if all(evalsign(g, f) == want for g in gs):
                sep.append(f)
    return None

total = tri = 0
for n in range(1, N + 1):
    rows = {}
    weights = {k: W[n - sum(k)] * h for k, h in H.items()}
    profile = Counter()
    gs = []
    for u in range(min(n, N - n) + 1):
        for t in range(n - u + 1):
            m = n - u - t
            for a in range(m // 2 + 1):
                b = m - a
                k = (a, b, t, u)
                row = rows[k] = partitions(a, b, t, u, prev)
                connected = n == 1 or u > 0 or (t and m) or (not t and not a)
                if not connected:
                    continue
                assert row[k] == 1
                H[k] = (-X)**(n-1) - sum(c * weights[l] for l, c in row.items()
                                          if l != k)
                if u or not (a and t):
                    continue
                g = gamma(H[k], n)
                sf, left, right = sturm(g)
                profile[(len(g)-1, sf, left, right)] += 1
                if left - right != sf:
                    print("DEFICIT", k, "G ascending", g,
                          "square-free degree, variations", (sf, left, right),
                          flush=True)
                    raise SystemExit
                total += 1
                tri += (t == 3)
                gs.append(g)
                if (a, b, t) in {(2, 3, 3), (3, 3, 3), (1, 8, 9)}:
                    print("example", (a, b, t), g, (sf, left, right))
    prev = rows
    if gs:
        print("rank", n-1, "(deg,sqf,V(-inf),V(0)):counts", dict(profile),
              "cumulative", total, flush=True)
        if n in (9, 16, 20, N):
            print("common interior separators, from 0 towards -inf:",
                  common_separators(gs), flush=True)
print("DONE", total, "triples;", tri, "with t=3", flush=True)
```
