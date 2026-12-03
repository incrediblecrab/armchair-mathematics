```python
from functools import cache
from itertools import accumulate, combinations_with_replacement, product
import numpy as np

K = 61
ONE = np.array([1], dtype=object)
ZERO = np.array([], dtype=object)

def mul(a, b):
    if not len(a) or not len(b):
        return ZERO
    if len(a) == 1 and a[0] == 1:
        return b
    if len(b) == 1 and b[0] == 1:
        return a
    return np.convolve(a, b)

def dominates(a, b):
    return all(x >= y for x, y in zip(accumulate(a), accumulate(b)))

def energy(a):
    return sum(x * (x - 1) // 2 for x in a)

def nstat(a):
    return sum(i * x for i, x in enumerate(a))

@cache
def gaussian(n, j):
    if j == 0 or j == n:
        return ONE
    a, b = gaussian(n - 1, j), gaussian(n - 1, j - 1)
    out = np.zeros(j * (n - j) + 1, dtype=object)
    out[:len(a)] += a
    out[n-j:n-j+len(b)] += b
    return out

@cache
def branches(a, removed):
    out = []
    for b in product(*(range(y, x + 1) for x, y in zip(a, a[1:]))):
        if sum(b) != sum(a) - removed:
            continue
        w = ONE
        for x, y, z in zip(a, a[1:], b):
            w = mul(w, gaussian(x - y, x - z))
        out.append((b, w))
    return out

@cache
def monomial(a, g):
    # [x^g] W_a(x;t); a and g include trailing zeros.
    if a == g:
        return ONE
    if not dominates(a, g):
        return ZERO
    out = np.zeros(energy(a) - energy(g) + 1, dtype=object)
    for b, w in branches(a, g[-1]):
        p = mul(w, monomial(b, g[:-1]))
        assert len(p) <= len(out)
        out[:len(p)] += p
    assert out[-1] == 1
    return out

def test(r):
    lam = (4,) * (2*r) + (2,) * r
    mu = (3,) * (2*r) + (2,) * (2*r)
    U, L = (4*r, 4*r, 2*r, 0), (3*r, 3*r, 2*r, 2*r)
    delta = nstat(mu) - nstat(lam)
    D = K * nstat(L) + nstat(mu)
    assert delta == energy(U) - energy(L) == 5*r*r

    interval = [g for g in combinations_with_replacement(range(U[0], -1, -1), 4)
                if sum(g) == sum(U) and dominates(U, g) and dominates(g, L)]
    assert interval[0] == U and interval[-1] == L

    # Expand t^delta W_U(t^-1) in W_a(t). Keep the entire shifted
    # polynomial through elimination, not just its first 61 coefficients.
    entries = {}
    for g in interval:
        m = monomial(U, g)
        rhs = np.zeros(delta + energy(U) - energy(g) + 1, dtype=object)
        assert len(m) <= delta + 1
        rhs[delta+1-len(m):delta+1] = m[::-1]
        for a, e in entries.items():
            if dominates(a, g):
                p = mul(e, monomial(a, g))
                assert len(p) <= len(rhs)
                rhs[:len(p)] -= p
        assert sum(rhs) == int(g == U)
        assert sum(rhs[::2]) - sum(rhs[1::2]) == (-1)**delta * int(g == U)
        entries[g] = rhs

    b = entries[L]
    assert b[0] == 1
    c = b[:K].copy()
    for i, width in enumerate(lam):
        for j in range(width):
            hook = K * (width - 1 - j) + L[j] - i
            c = mul(c, np.ones(min(hook, K), dtype=object))[:K]
    c = list(map(int, c))
    assert len(c) == K and c[0] == 1

    print(f"r={r} D={D} delta={delta} interval={len(interval)}")
    print("shifted reciprocal transition, offsets 0..60:", list(map(int, b[:K])))
    print("normalized coefficients, offsets 0..60:", c)
    print("negative (degree, coefficient):", [(D-j, x) for j, x in enumerate(c) if x < 0])
    print("positive count, min, max, sum, strictly increasing:",
          sum(x > 0 for x in c), min(c), max(c), sum(c),
          all(x < y for x, y in zip(c, c[1:])), flush=True)
    monomial.cache_clear()
    branches.cache_clear()

for r in (3, 4):
    test(r)
```
