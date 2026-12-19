```python
from functools import lru_cache
from math import gcd, isqrt
from fractions import Fraction

Q = 1_000_000
edges = (4096, 10_000, 100_000, Q)
spf = list(range(Q + 1))
for l in range(3, isqrt(Q) + 1, 2):
    if spf[l] == l:
        for j in range(l*l, Q + 1, 2*l):
            if spf[j] == j:
                spf[j] = l

@lru_cache(None)
def local(l, z):
    # z is the entire l-primary part of q. The bits denote u, v, w.
    m = z**4
    roots = [(1, 1), (m - 1, 2)]
    if l % 4 == 1:
        a = 2
        while pow(a, (l - 1)//2, l) == 1:
            a += 1
        t = pow(a, (m//l)*(l - 1)//4, m)
        assert t*t % m == m - 1
        roots.extend(((t, 4), (m - t, 4)))
    return m, roots

def blocks(p, q):
    u = v = w = 1
    n = q
    while n > 1:
        l = spf[n]
        z = 1
        while n % l == 0:
            z *= l
            n //= l
        m = z**4
        if p % m == 1:
            u *= z
        elif p % m == m - 1:
            v *= z
        else:
            assert (p*p + 1) % m == 0
            w *= z
    return u, v, w

# For fixed q, R = q^9/[p^3(p^4-1)] strictly decreases for p>1.
# Track exact maxima independently for all allocations and for u,v,w>1.
counts = {}
best = {}
hits = []
for q in range(3, Q + 1, 2):
    edge = next(e for e in edges if q <= e)
    n = q
    B = 1
    roots = [(0, 0)]
    while n > 1:
        l = spf[n]
        z = 1
        while n % l == 0:
            z *= l
            n //= l
        m, loc = local(l, z)
        if B == 1:
            roots = loc
        else:
            inv = pow(B, -1, m)
            roots = [(r + B*(((t-r)*inv) % m), mask | bit)
                     for r, mask in roots for t, bit in loc]
        B *= m
    assert B == q**4
    all_p = min(p for p, mask in roots if p != 1)
    full = [p for p, mask in roots if mask == 7]
    for name, count, p in (("all", len(roots)-1, all_p),
                            ("three", len(full), min(full) if full else None)):
        key = (edge, name)
        counts[key] = counts.get(key, 0) + count
        if p is None:
            continue
        U = p**4 - 1
        k, rem = divmod(U, B)
        assert rem == 0 and k >= 2 and gcd(p, k*q) == 1
        num, den = q**9, p**3*U
        if key not in best or num*best[key][1] > best[key][0]*den:
            best[key] = num, den, p, q, k
        if num > den:
            hits.append((name, p, q, k, blocks(p, q), U**2, (p*k*q)**3))

print("q cap:", Q, "hits (minimum p per q and category):", hits[:10])
lower = 1
for edge in edges:
    for name in ("all", "three"):
        key = edge, name
        num, den, p, q, k = best[key]
        u, v, w = blocks(p, q)
        assert u*v*w == q and (name != "three" or min(u, v, w) > 1)
        assert Fraction(num, den) == Fraction((p**4-1)**2, (p*k*q)**3)
        print((lower, edge), name, "eligible least residues:", counts[key],
              "max R:", Fraction(num, den), "p,q,k:", (p, q, k),
              "u,v,w:", (u, v, w))
    lower = edge + 1
```
