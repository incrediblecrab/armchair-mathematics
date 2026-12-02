```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb

u = [None] + [Fraction(1 << k, (1 << k) - 1) for k in range(1, 61)]

@cache
def segment(s, h, all_leaves):
    if all_leaves:
        return (-1)**(s - 1 + h) * u[s + h]
    return (-1)**(s - 1) * sum(
        (-1)**j * comb(h, j) * (1 << (h - j)) * u[s + j]
        for j in range(h + 1)
    )

@cache
def ps_half(c, all_leaves=False):
    if not c:
        return Fraction(1)
    total = 0
    h = 0
    for s, part in enumerate(reversed(c), 1):
        h += part - 1
        total += ps_half(c[:-s], all_leaves) * segment(s, h, all_leaves)
    return total

def composition(a, b, r):
    return tuple(x for k in r for x in ((a,) + (a+b,) * (k-1) + (b,)))

def p4(c):
    d = list(c)  # degree minus one on the spine; leaves contribute zero
    d[0] -= 1
    d[-1] -= 1
    return sum(x*y for x, y in zip(d, d[1:]))

P = 1_000_000_007
def residue(f):
    return f.numerator * pow(f.denominator, -1, P) % P

assert ps_half((1, 1)) == u[1]**2 - u[2]
assert all(((1 << k) - 1) % P for k in range(1, 61))
seed = (3, 4, 3, 7, 4, 3, 7, 4)
assert composition(3, 4, (1, 2, 2)) == seed

raw, iso, tested, p4_equal = (Counter() for _ in range(4))
ties = []
certificate = 1
for a, b in combinations(range(2, 9), 2):
    for m in (3, 4, 5):
        for r in product((1, 2, 3), repeat=m):
            n = (a+b) * sum(r)
            if not 33 <= n <= 60:
                continue
            raw[m] += 1
            A, B = composition(a, b, r), composition(b, a, r)
            assert sum(A) == sum(B) == n
            assert (A == B[::-1]) == (r == r[::-1])
            if A == B[::-1]:
                iso[m] += 1
                continue
            if r > r[::-1]:  # reversing r gives the same unordered tree pair
                continue
            tested[m] += 1
            assert ps_half(A, True) == ps_half(B, True)
            x, y = ps_half(A), ps_half(B)
            diff = x - y
            certificate = certificate * residue(diff) % P
            if p4(A) == p4(B):
                p4_equal[m] += 1
            if not diff:
                ties.append((a, b, r, A, B))
            if A == seed:
                print("seed P4:", p4(A), p4(B))
                print("seed stable values mod", P, "in stated order:", residue(x), residue(y))

for m in (3, 4, 5):
    assert raw[m] == iso[m] + 2*tested[m]
    print("blocks, in-range parameters, isomorphic, distinct rival pairs, P4-tied:",
          m, raw[m], iso[m], tested[m], p4_equal[m])
print("total distinct rival pairs:", sum(tested.values()))
print("all-leaf contributions agreed for every tested pair")
print("product of stable differences at 1/2 mod", P, "=", certificate)
print("exact rational ties:", len(ties), ties)
```
