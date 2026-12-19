```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import groupby
from math import factorial, lcm, prod

dims = (6, 9, 12)
M = 3 * lcm(*(d // (d & -d) for d in range(1, max(dims) + 1)))

# Eigenvalues are exponents of a primitive M-th root in characteristic 2.
# The unitary Frobenius acts on these exponents by multiplication by -2.
@cache
def orbit(x):
    o = [x]
    y = -2 * x % M
    while y != x:
        o.append(y)
        y = -2 * y % M
    return tuple(sorted(o))

@cache
def cycle(d, a):
    b = d & -d
    m = d // b
    # X^d - omega^a has m distinct roots, each in one size-b Jordan block.
    roots = {(a * pow(b, -1, 3) % 3 + 3*k) * (M // (3*m))
             for k in range(m)}
    assert all((d*x - a*(M//3)) % M == 0 for x in roots)
    orbits = {orbit(x) for x in roots}
    assert sum(map(len, orbits)) == m
    return tuple((o[0], b) for o in sorted(orbits))

def centralizer(key):
    order = 1
    for x, blocks in groupby(key, key=lambda pair: pair[0]):
        h = len(orbit(x))
        Q = 2**h
        sizes = [b for _, b in blocks]
        mult = Counter(sizes)
        exponent = sum(min(b, c) for b in sizes for c in sizes)
        for t in mult.values():
            exponent -= t*(t+1)//2
            order *= prod(Q**i - (-1)**(h*i) for i in range(1, t+1))
        order *= Q**exponent
    return order

for n in dims:
    U = 2**(n*(n-1)//2) * prod(2**i - (-1)**i for i in range(1, n+1))
    W = 3**n * factorial(n)  # full unitary stabilizer of the coordinate frame
    labels = [(d, a) for d in range(1, n+1) for a in range(3)]
    witnesses = Counter()
    types = 0

    def visit(left, start, det, blocks, z):
        global types
        if not left:
            if det % 3 == 0:
                assert W % z == 0
                witnesses[tuple(sorted(blocks))] += W // z
                types += 1
            return
        for j in range(start, len(labels)):
            d, a = labels[j]
            if d > left:
                break
            block = cycle(d, a)
            zj = z
            for t in range(1, left//d + 1):
                zj *= 3*d*t  # wreath-product centralizer for t identical cycles
                visit(left-t*d, j+1, det+t*a, blocks+block*t, zj)

    visit(n, 0, 0, (), 1)
    assert sum(witnesses.values()) == W // 3
    covered = 0
    for key, hits in witnesses.items():
        C = centralizer(key)
        assert U % C == 0 and (hits*C) % W == 0
        covered += U // C  # whole U-class lies in SU and fixes some frame
    SU = U // 3
    assert covered % 3 == 0  # central scalar triples, since 3 divides n
    delta = Fraction(SU-covered, SU)
    print(f"n={n} frames={U//W} labelled_types={types} covered_U_classes={len(witnesses)}")
    print(f"PSU_derangements={(SU-covered)//3} PSU_order={SU//3}")
    print(f"delta={delta} gap={delta-Fraction(89,325)} approx={float(delta):.9f}")
```
