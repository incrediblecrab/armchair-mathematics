```python
from fractions import Fraction as F
from itertools import product
from math import prod

def gl_order(n, q=2):
    return prod(q**n - q**i for i in range(n))

def mobius_weight(q, k):
    return F((-1)**k, prod(q**i - 1 for i in range(1, k + 1)))

def p(j):
    return sum(mobius_weight(2, i) for i in range(j + 1))

def b(j):
    # After excluding fixed vectors, invert on the F_4-subspaces
    # of ker(g^2+g+I). A marked k-space has centralizer GL_k(4)
    # on its binary 2k-space; the quotient must have no fixed vector.
    return sum(mobius_weight(4, k) * p(j - 2*k) for k in range(j//2 + 1))

target = F(89, 325)
quadratic_floor = p(3)
cubic_floor = 2 * (p(3) - p(2)/3)
print("p2, p3:", p(2), p(3))
print("uniform floors and margins:",
      [(str(v), str(v - target)) for v in (quadratic_floor, cubic_floor)])

for r, m in [(2, 2), (3, 2), (3, 5)]:
    n = r*m
    strata = [p(n-1)] if r == 2 else [b(n-1), b(n-2)]
    mass = sum(strata)
    count = mass * gl_order(n)
    assert count.denominator == 1
    assert mass >= (quadratic_floor if r == 2 else cubic_floor) > target
    print(f"r={r}, m={m}: strata={[str(s) for s in strata]}, "
          f"certified mass={mass}, certified count={count}, |G|={gl_order(n)}")

# The cubic m=1 case has b(2)=b(1)=0. Count from the coset
# fixed-point criterion directly in GL_3(2).
I = tuple(range(8))
G = set()
for a, d, c in product(range(1, 8), repeat=3):
    g = tuple((a if x & 1 else 0) ^ (d if x & 2 else 0) ^
              (c if x & 4 else 0) for x in I)
    if len(set(g)) == 8:
        G.add(g)

def compose(g, h):
    return tuple(g[y] for y in h)

def conjugate(g, h):
    inv = tuple(g.index(x) for x in I)
    return compose(compose(g, h), inv)

# Multiplication by t in F_2[t]/(t^3+t+1).
s = tuple((x << 1) ^ (0b1011 if x & 4 else 0) for x in I)
C, h = set(), I
for _ in range(7):
    C.add(h)
    h = compose(s, h)
assert len(C) == 7 and h == I
H = {g for g in G if conjugate(g, s) in C}
fixed_somewhere = {conjugate(g, h) for g in G for h in H}
D = len(G - fixed_somewhere)
assert len(G) == gl_order(3) and len(H) == 21
print(f"r=3, m=1: |G|={len(G)}, |H|={len(H)}, degree={len(G)//len(H)}, "
      f"D={D}, exact delta={F(D, len(G))}, margin={F(D, len(G))-target}")
```
