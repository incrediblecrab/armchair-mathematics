```python
from collections import Counter
from functools import reduce
from itertools import product
from math import gcd
import hashlib

def rot(u, t, n):
    return ((u << t) & ((1 << n) - 1)) | (u >> (n-t))

def normalize(den, z):
    g = reduce(gcd, z.values(), den)
    return den // g, {u: a // g for u, a in z.items() if a}

def check(n, D, cert):
    den, z = cert
    assert den > 0 and z[0] == den and min(z.values()) > 0
    assert sum(z.values()) == den * (1 << D.bit_count())
    assert all(z.get(rot(u, 1, n)) == a for u, a in z.items())
    for t in range(n):
        E = rot(D, t, n)
        bins = Counter()
        for u, a in z.items():
            bins[u & E] += a
        assert len(bins) == 1 << D.bit_count() and set(bins.values()) == {den}
    return n * (1 << D.bit_count())

def orbit_weights(n, den, pairs):
    z = {}
    for u, a in pairs:
        for v in {rot(u, t, n) for t in range(n)}:
            assert v not in z
            z[v] = a
    return den, z

def double(m, D, base):
    # Residues r modulo m hit at least once (P), or twice (Q), by D.
    L = D & ((1 << m) - 1)
    H = D >> m
    P, Q = L | H, L & H
    dp, zp = base[P]
    dq, zq = base[Q]
    # The unaveraged weight on (a, a XOR b) is q_P(a) q_Q(b).
    # On a translated D, both hits fix b on Q+t. Given any such b,
    # the specified pattern then fixes a on P+t, with no other constraints.
    n = 2*m
    raw = {a | ((a ^ b) << m): x*y for a, x in zp.items() for b, y in zq.items()}
    assert len(raw) == len(zp)*len(zq)
    z = Counter()
    for u, a in raw.items():
        for t in range(n):
            z[rot(u, t, n)] += a
    return normalize(n*dp*dq, z)

def small_base(n, D):
    d = D.bit_count()
    if not d:
        return 1, {0: 1}
    roots = [i for i in range(n) if D >> i & 1]
    free = [i for i in range(n) if not (D >> i & 1)]
    for extra in product(range(1, 1 << d), repeat=len(free)):
        cols = [0]*n
        for j, i in enumerate(roots):
            cols[i] = 1 << j
        for i, v in zip(free, extra):
            cols[i] = v
        C = [0]
        for j in range(d):
            r = sum(((c >> j) & 1) << i for i,c in enumerate(cols))
            C += [u ^ r for u in C]
        if all(len({u & rot(D,t,n) for u in C}) == len(C) for t in range(n)):
            z = Counter(rot(u,t,n) for u in C for t in range(n))
            return normalize(n, z)
    raise AssertionError(("no base certificate", n, D))

for m in (3, 5):
    base = {D: small_base(m, D) for D in range(1 << m)}
    for D, cert in base.items():
        check(m, D, cert)
    equations, hist = 0, Counter()
    for D in range(1 << (2*m)):
        cert = double(m, D, base)
        equations += check(2*m, D, cert)
        hist[cert[0]] += 1
    print("doubled n, all labeled D, exact (D,shift,pattern) sums verified, denominators:",
          2*m, 1 << (2*m), equations, sorted(hist.items()), flush=True)

# Lift two of the genuinely fractional orbit witnesses, not just linear codes.
m = 17
base = {
    3: orbit_weights(m, 85, [(0,85),(43867,11),(65279,4)]),
    11: orbit_weights(m, 357, [(0,357),(11051,18),(11975,39),
                               (22939,29),(31415,60),(48091,1)]),
}
for E, cert in base.items():
    check(m, E, cert)
D = 3 | (11 << m)
cert = double(m, D, base)
equations = check(2*m, D, cert)
den, z = cert
digest = hashlib.sha256(repr(sorted(z.items())).encode("ascii")).hexdigest()
print("n=34, D positions, denominator, positive vectors, total numerator,"
      " exact projection equations, numerator digest:",
      [i for i in range(34) if D >> i & 1], den, len(z), sum(z.values()),
      equations, digest, flush=True)
```
