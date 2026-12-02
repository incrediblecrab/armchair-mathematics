```python
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from functools import cache
from math import lcm, prod

N = 10
L = lcm(*(3**d - 1 for d in range(1, N + 1)))

# Exponent a modulo L represents a root of unity; Frobenius sends a to 3a.
# Each orbit labels one monic irreducible with nonzero constant term.
owner, rep, degree, detbit = {}, [], [], []
for d in range(1, N + 1):
    for a in range(0, L, L // (3**d - 1)):
        if a in owner:
            continue
        j, b, orbit = len(rep), a, []
        while b not in owner:
            owner[b] = j
            orbit.append(b)
            b = 3*b % L
        assert b == a and len(orbit) == d
        norm = sum(orbit) % L
        assert norm in (0, L//2)
        rep.append(a)
        degree.append(d)
        detbit.append(int(norm != 0))

stop = [bisect_right(degree, r) for r in range(N + 1)]
neg = [owner[(a + L//2) % L] for a in rep]
pullback = {}
for j in range(stop[N//2]):
    a = rep[j]
    assert a % 2 == 0
    # The factors of f(x^2) are the Frobenius orbits of both square roots.
    factors = {owner[a//2], owner[(a//2 + L//2) % L]}
    assert sum(degree[k] for k in factors) == 2*degree[j]
    pullback[j] = tuple(sorted(factors))

@cache
def partitions(n, lo=1):
    if n == 0:
        return ((),)
    return tuple((e,) + tail for e in range(lo, n + 1)
                 for tail in partitions(n-e, e))

blocks = {}
for d in range(1, N + 1):
    q = 3**d
    blocks[d] = []
    for s in range(1, N//d + 1):
        for p in partitions(s):
            mult = Counter(p)
            indices = [i for h in mult.values() for i in range(1, h+1)]
            end_dim = sum(min(a, b) for a in p for b in p)
            z = q**(end_dim - sum(indices)) * prod(q**i-1 for i in indices)
            linear = d % 2 == 0 or all(h % 2 == 0 for h in mult.values())
            blocks[d].append((s*d, s, p, z, linear))

def types(left, start=0, t=(), c=1, det=0, linear=True):
    if not left:
        yield t, c, det, linear
        return
    for j in range(start, stop[left]):
        for dim, s, p, z, ok in blocks[degree[j]]:
            if dim > left:
                break
            yield from types(left-dim, j+1, t+((j, p),), c*z,
                             det ^ (detbit[j] & (s % 2)), linear and ok)

for m in (2, 3, 4, 5):
    n = 2*m
    semi = set()
    for t, _, det, _ in types(m):
        if det != m % 2:  # det of the pullback is (-1)^m times the norm determinant
            continue
        image = tuple(sorted((k, p) for j, p in t for k in pullback[j]))
        assert image not in semi
        semi.add(image)

    gl = prod(3**n - 3**i for i in range(n))
    sl = gl//2
    counts, elements = [0]*4, [0]*4
    for t, c, det, linear in types(n):
        if det:
            continue
        semilinear = t in semi
        # Independent check: is the complete type unchanged by g -> -g?
        assert semilinear == (t == tuple(sorted((neg[j], p) for j, p in t)))
        i = int(linear) + 2*int(semilinear)
        size, remainder = divmod(gl, c)
        assert not remainder
        counts[i] += 1
        elements[i] += size

    assert sum(elements) == sl and counts[2] + counts[3] == len(semi)
    delta, lin_only, extra, both = [Fraction(x, sl) for x in elements]
    assert (delta * (gl//4)).denominator == 1
    print("m =", m, "| types [neither, linear only, semilinear only, both] =", counts)
    print("linear mass =", lin_only + both, "| overlap =", both, "| added =", extra)
    print("delta =", delta, "| delta - 89/325 =", delta - Fraction(89, 325))
```
