```python
from itertools import product
from math import comb, isqrt
from fractions import Fraction
import sympy as sp

n, k = 17, 12
F = (1 << k) - 1
wt = int.bit_count

# Under avoidance, projection onto D is injective for nonempty D;
# onto its complement, only the original pair may collide.
dist = [d for d in range(1, k + 1)
        if 2**d >= n and 2**(k-d) + 1 >= n]
assert dist == [5, 6, 7, 8]
print("possible distances under avoidance:", dist)

# Translate a distance-eight edge to (0,255). Its four agreement
# columns see all 16 patterns exactly once, plus one extra zero.
D, A = 255, F ^ 255
projection = list(range(16)) + [0]
assert [sum(p >> j & 1 for p in projection) for j in range(4)] == [8]*4
thirds = [A | t for t in range(256)
          if wt(A | t) in dist and wt((A | t) ^ D) in dist]
assert len(thirds) == comb(8, 4)
for z in thirds:
    assert wt(z) == wt(z ^ D) == 8
    # In each column the agreeing pair supplies the global majority,
    # by applying the same projection count to that edge.
    maj = D & z  # bitwise majority of (0,D,z)
    blocks = (maj, D ^ maj, z ^ maj)
    assert all(wt(b) == 4 for b in blocks)
    assert blocks[0] | blocks[1] | blocks[2] == F
    admissible_extras = [v for v in range(F + 1) if wt(v) == 4
                         and all(wt(v ^ b) >= 5 for b in blocks)]
    assert not admissible_extras
print("normalized complementary rows:", len(thirds),
      "; additional weight-four rows in every case: 0")

cross = max(i*(n-i) for i in range(n+1))
upper = n*k*k + 2*cross*(k-2*5)**2 + 2*comb(3,2)*(k-2*8)**2
lower = Fraction((n*k)**2, k)
assert (cross, upper, lower) == (72, 3120, 3468)
print("Gram trace-square lower, upper, contradiction gap:", lower, upper, lower-upper)

# Enumerate all applicable ordered support masks. For nested masks
# the first pair uses its sum, including when both masks are equal.
counts = []
for nested in (False, True):
    total = equal = 0
    for B in range(F+1):
        pool = B if nested else F ^ B
        C = pool
        while True:
            first_covers = B if nested else F ^ B
            assert (first_covers | (F ^ C)) == F
            total += 1
            equal += B == C
            if C == 0:
                break
            C = (C-1) & pool
    counts.append((total, equal))
assert counts == [(3**12, 1), (3**12, 2**12)]
print("disjoint and nested mask counts (total,equal):", counts)

# At 2, one of x-y, x+y has valuation exactly one for odd roots.
assert all(sorted(((x-y) % 4, (x+y) % 4)) == [0,2]
           for x,y in product((1,3), repeat=2))

d,e,f,s,R,m,h = sp.symbols("d e f s R m h", positive=True)
H = lambda gap, U: (gap-U)**2/(4*U)  # starting square / q, U = u^2/q
P = (4*e**2-s**2)*R**2 + 4*s*(d-e-2*f)*R + s**2-4*d**2
assert sp.cancel(8*s*R*(H(e,s/(2*R))-H(d,s*R/2)-f)-P) == 0
assert sp.cancel(4*m*h*H(d,m/h)-(h*d-m)**2) == 0
print("reconstruction identities exact; after s=2e=2d, linear coefficient:",
      sp.expand(P.subs({s:2*d, e:d})).coeff(R))

# Equal nonempty supports: (1,5) and (5,7) both flip modulo 3.
q,u,w = 24,1+5,7-5
S, ratio, U = Fraction(2*u*w,q), Fraction(u,w), Fraction(u*u,q)
assert P.subs({d:1,e:1,f:1,s:S,R:ratio}) == 0
assert (4*U.numerator*U.denominator, (U.denominator-U.numerator)**2) == (24,1)
print("equal-support witness (s,R,u^2/q):", S, ratio, U)

hits = [i for i in range(100) if isqrt(1+24*i)**2 == 1+24*i]
print("Q(100;24,1):", len(hits), "indices:", hits)
```
