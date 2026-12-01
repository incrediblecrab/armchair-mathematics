```python
from functools import cache
from math import comb
import sympy as sp

z = sp.Symbol("z")

def split(mask):
    j = mask.bit_length()
    return j, mask ^ (1 << (j - 1))

@cache
def boolean(n, mask):
    if not mask:
        return 1
    j, rest = split(mask)
    return comb(n, j) * boolean(j, rest)

@cache
def legs(k, mask):
    if not mask:
        return 1
    j, rest = split(mask)
    assert 1 <= j <= k
    v = (1 << j) * comb(k, j) * boolean(j, rest)
    if j >= 2:
        v += comb(k, j - 1) * legs(j - 1, rest)
    return v

def spike_flags(r, m, mask):
    if not mask:
        return 1
    j, rest = split(mask)
    if j < r - 1:
        v = (1 << j) * comb(r, j) * boolean(j, rest)
    else:
        v = ((1 << (r - 1)) - m) * boolean(r, rest)
        v += m * r * boolean(r - 1, rest)
    if j >= 2:
        v += comb(r, j - 1) * legs(j - 1, rest)
    return v

def gamma(r, m):
    q = r - 1
    size = 1 << q
    h = [spike_flags(r, m, mask) for mask in range(size)]
    for i in range(q):
        bit = 1 << i
        for mask in range(size):
            if mask & bit:
                h[mask] -= h[mask ^ bit]
    assert min(h) >= 0
    g = [0] * (q // 2 + 1)
    for S in range(size // 2):
        if not (S & (S << 1)):
            g[S.bit_count()] += h[(size - 1) ^ S]
    return g

def lift(r, g):
    q = r - 1
    return [sum(c * comb(q - 2*i, j - i) for i, c in enumerate(g)
                if 0 <= j - i <= q - 2*i) for j in range(r)]

def eulerian(r):
    a = [1]
    for n in range(2, r + 1):
        a = [(j + 1) * (a[j] if j < n - 1 else 0)
             + (n - j) * (a[j - 1] if j else 0) for j in range(n)]
    return a

def variations(values):
    signs = [sp.sign(v) for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm_pair(p):
    seq = p.sqf_part().sturm()
    return (variations([(-1)**f.degree() * f.LC() for f in seq]),
            variations([f.TC() for f in seq]))

def intervals(p):
    data = p.intervals(eps=sp.Rational(1, 10**14))
    if len(data) != p.degree() or any(k != 1 or b >= 0 for (a, b), k in data):
        return None
    return [ab for ab, k in data]

def cut_between(lo, hi):
    for k in range(64):
        for c in (-sp.Integer(2)**k, -sp.Rational(1, 2**k)):
            if lo < c < hi:
                return c
    return (lo + hi) / 2

for r in range(7, 15):
    N = 1 << (r - 1)
    a, one, b = [gamma(r, m) for m in (0, 1, N)]
    delta = [y - x for x, y in zip(a, one)]
    assert b == [x + N*y for x, y in zip(a, delta)]
    assert lift(r, delta) == eulerian(r)
    P, Q = [sp.Poly.from_list(v[::-1], z, domain=sp.ZZ) for v in (a, b)]
    d = (r - 1) // 2
    assert P.degree() == Q.degree() == d and min(a + b) > 0
    print("r", r, "N", N, "g0", a, "increment", delta)
    print("endpoint Sturm", sturm_pair(P), sturm_pair(Q))
    I, J = intervals(P), intervals(Q)
    if I is None or J is None:
        print("NEEDS INDIVIDUAL STURM", r, flush=True)
        continue
    cuts = []
    for i in range(d - 1):
        lo = max(I[i][1], J[i][1])
        hi = min(I[i+1][0], J[i+1][0])
        if lo >= hi:
            break
        cuts.append(cut_between(lo, hi))
    if len(cuts) != d - 1:
        print("NEEDS INDIVIDUAL STURM", r, flush=True)
        continue
    for p in (P, Q):
        assert all((-1)**(d-i-1) * p.eval(c) > 0 for i, c in enumerate(cuts))
    shifts = ["right" if x[1] < y[0] else "left" if y[1] < x[0] else "unresolved"
              for x, y in zip(I, J)]
    print("certified common cuts", cuts, "root shifts", shifts, flush=True)
```
