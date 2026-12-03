```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import groupby
from math import factorial, gcd, lcm, prod

N = 12
M = 3 * lcm(*(k // (k & -k) for k in range(1, N + 1)))
cycles = [(k, a) for k in range(1, N + 1) for a in range(3)]

@cache
def orbit(t):
    s = t
    members = []
    while not members or s != t:
        members.append(s)
        s = (-2 * s) % M
    return min(members), len(members)

@cache
def cycle_blocks(k, a):
    # With omega = zeta^(M/3), these are all distinct roots of X^k-omega^a.
    h = k & -k
    m = k // h
    b = a * pow(h, -1, 3) % 3
    roots = {(M // (3 * m)) * (b + 3*j) for j in range(m)}
    assert all(k*t % M == a*(M//3) for t in roots)
    reps = {orbit(t)[0] for t in roots}
    assert sum(orbit(r)[1] for r in reps) == m
    # The companion block gives one Jordan block of size h at each root.
    return tuple((r, h) for r in sorted(reps))

def monomial_types(rem, start=0, det=0, path=()):
    if rem == 0:
        if det == 0:
            yield path
        return
    for i in range(start, len(cycles)):
        k, a = cycles[i]
        if k > rem:
            break
        yield from monomial_types(rem-k, i, (det+a) % 3, path+((k, a),))

@cache
def primary_centralizer(d, blocks):
    Q = 2**d
    mult = Counter(blocks)
    e = sum(min(i, j) for i in blocks for j in blocks)
    shift = sum(v*(v+1)//2 for v in mult.values())
    return Q**(e-shift) * prod(Q**i - (-1)**(d*i)
                               for v in mult.values() for i in range(1, v+1))

def centralizer(key):
    return prod(primary_centralizer(orbit(r)[1], tuple(h for _, h in group))
                for r, group in groupby(key, key=lambda rh: rh[0]))

target = Fraction(89, 325)
best = None
print("n | frame index | covered U-classes | exact delta | decimal")
for n in range(4, N+1):
    U = 2**(n*(n-1)//2) * prod(2**i - (-1)**i for i in range(1, n+1))
    H = 3**n * factorial(n)
    frames, rem = divmod(U, H)
    assert rem == 0 and (n not in (4, 5) or frames == {4:40, 5:1408}[n])

    hits = defaultdict(int)
    for typ in monomial_types(n):
        key = tuple(sorted(block for ka in typ for block in cycle_blocks(*ka)))
        wreath_c = prod((3*k)**v * factorial(v)
                        for (k, a), v in Counter(typ).items())
        assert H % wreath_c == 0
        hits[key] += H // wreath_c
    assert sum(hits.values()) == H//3

    covered = incidences = 0
    cert = {}
    for key, count in sorted(hits.items()):
        c = centralizer(key)
        size, rem = divmod(U, c)
        assert rem == 0 and sum(orbit(r)[1]*h for r, h in key) == n
        fixed, rem = divmod(c*count, H)
        assert rem == 0 and 1 <= fixed <= frames
        incidences += fixed * size
        covered += size
        cert[key] = c
    SU = U//3
    assert incidences == SU
    z = gcd(n, 3)
    assert (SU-covered) % z == 0
    delta = Fraction((SU-covered)//z, SU//z)
    print(n, frames, len(cert), delta, f"{float(delta):.8f}", sep=" | ")
    if best is None or delta < best[0]:
        best = delta, n, (SU-covered)//z, SU//z, Counter(cert.values())
    if delta < target:
        print("COUNTEREXAMPLE:", n, "M =", M,
              "(least exponent in -2 orbit, Jordan block size) tuples -> |C_U|")
        for key, c in cert.items():
            print(key, c)

delta, n, D, G, hist = best
print("minimum: n =", n, "D =", D, "|PSU| =", G, "delta - target =", delta-target)
print("minimum-row covered |C_U| : number of classes =", sorted(hist.items()))
```
