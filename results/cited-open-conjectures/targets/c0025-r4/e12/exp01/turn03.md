```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import lcm, prod

@cache
def parts(n, cap):
    if not n:
        return ((),)
    return tuple((j,) + p for j in range(1, min(n, cap) + 1)
                 for p in parts(n - j, j))

@cache
def unitary_factor(k, p):
    q = 2**k
    mult = Counter(p)
    e = sum(min(a, b) for a in p for b in p) - sum(m*m for m in mult.values())
    return q**e * prod(q**(m*(m-1)//2) *
                       prod(q**i - (-1)**(k*i) for i in range(1, m+1))
                       for m in mult.values())

def audit(n):
    U = 2**(n*(n-1)//2) * prod(2**i - (-1)**i for i in range(1, n+1))
    S, G = U//3, U//9

    # Start on the stabilizer side. Apart from 1, a joint orbit under
    # squaring and inversion has size 2k, and its roots have orders
    # dividing 2^k-1 or 2^k+1.
    moduli = {2**k + sign for k in range(1, n//2 + 1) for sign in (-1, 1)}
    L = lcm(*moduli)
    T = L//3
    available = {a for m in moduli for a in range(0, L, L//m)}
    blocks = []
    while available:
        a = min(available)
        orb = set()
        b = a
        while b not in orb:
            orb.update((b, -b % L))
            b = 2*b % L
        assert orb <= available
        available -= orb
        rest = orb.copy()
        degrees = []
        while rest:
            b = min(rest)
            k = 0
            while b in rest:
                rest.remove(b)
                k += 1
                b = -2*b % L
            degrees.append(k)
        choices = []
        for m in range(1, n//len(orb) + 1):
            for p in parts(m, m):
                if a == 0 and any(j % 2 and t % 2 for j, t in Counter(p).items()):
                    continue
                choices.append((len(orb)*m, p, prod(unitary_factor(k, p) for k in degrees)))
        blocks.append((orb, choices))

    rows = defaultdict(lambda: [0, 0])
    seen = set()
    data = {}
    def visit(i, rem, c):
        if rem == 0:
            twists = {tuple(sorted(((a+t) % L, p) for a, p in data.items()))
                      for t in (0, T, 2*T)}
            # Two distinct reciprocal binary types cannot be scalar
            # translates: their two reciprocal symmetries would imply
            # invariance under that same order-three scalar.
            assert not seen.intersection(twists)
            seen.update(twists)
            s = 3 if all(j % 3 == 0 for p in data.values() for j in p) else 1
            assert U % (s*c) == 0
            lifted_mass = len(twists) * (U//(s*c))
            assert lifted_mass % 3 == 0
            row = rows[s, len(twists)]
            row[0] += 1
            row[1] += lifted_mass//3
            return
        if i == len(blocks):
            return
        visit(i+1, rem, c)
        orb, choices = blocks[i]
        for cost, p, factor in choices:
            if cost > rem:
                break
            for a in orb:
                data[a] = p
            visit(i+1, rem-cost, c*factor)
            for a in orb:
                del data[a]

    visit(0, n, 1)
    covered = sum(v[1] for v in rows.values())
    prior_M = {6: 14299619040, 12: 766957895383870632508096374695685468979200}
    assert covered*3 == prior_M[n]
    print("n =", n, "|SU| =", S, "|PSU| =", G)
    print("(SU splitting number, distinct scalar twists, binary types, covered PSU elements)")
    for (s, t), (count, mass) in sorted(rows.items()):
        print(s, t, count, mass)
    print("distinct lifted U-types:", len(seen))
    print("projective D, delta:", G-covered, Fraction(G-covered, G))
    print("integer margin 325D-89|PSU|:", 325*(G-covered)-89*G)

for n in (6, 12):
    audit(n)
```
