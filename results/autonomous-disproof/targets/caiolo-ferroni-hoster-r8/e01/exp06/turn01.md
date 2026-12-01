```python
from collections import Counter
from functools import cache
from math import comb
import sympy as s

@cache
def partitions(mask):
    if not mask:
        return ((),)
    first = mask & -mask
    rest = mask ^ first
    sub = rest
    out = []
    while True:
        out.extend((first | sub,) + p for p in partitions(rest ^ sub))
        if not sub:
            return tuple(out)
        sub = (sub - 1) & rest

@cache
def contractions(J):
    n = len(J)
    neighbors = [0] * (1 << n)
    connected = [False] * (1 << n)
    for B in range(1, 1 << n):
        first = B & -B
        neighbors[B] = neighbors[B ^ first] | J[first.bit_length() - 1]
    for B in range(1, 1 << n):
        reached = B & -B
        while (new := reached | (B & neighbors[reached])) != reached:
            reached = new
        connected[B] = reached == B

    counts = Counter()
    for remaining in range(1 << n):  # complement of the zero set
        for blocks in partitions(remaining):
            k = len(blocks)
            if k == n or not all(connected[B] for B in blocks):
                continue
            Q = tuple(sum(1 << j for j, C in enumerate(blocks)
                          if C != B and neighbors[B] & C) for B in blocks)
            exponent = remaining.bit_count() - k
            counts[Q, exponent] += 1
    return counts

@cache
def H(J, m):
    n = len(J)
    if n == 0:
        return (1,)
    h = [0] * n + [(-1)**n]
    # Propositions 4.6-4.7: (F*)^{-1} H* = (zeta^rev)^sgn.
    for (Q, e), count in contractions(J).items():
        d = n - len(Q)
        weight = -(-1)**d * count * m**e
        for i, v in enumerate(H(Q, m)):
            for j in range(d + 1):
                h[i + j] += weight * v
    assert h[n] == 0 and h[:n] == h[n-1::-1]
    return tuple(h[:n])

J = (0b1111000,) * 3 + (0b0000111,) * 4
m, y = s.symbols("m y")
samples = {}
for k in range(1, 8):
    h = H(J, k)
    gamma = []
    for i in range(4):
        gamma.append(h[i] - sum(comb(6 - 2*j, i-j) * gamma[j] for j in range(i)))
    samples[k] = gamma
print("H at m=1, ascending x:", H(J, 1))

# A contraction with k>0 blocks contributes degree <= (7-k)+(k-1);
# with k=0 its multiplicity is 1. The same induction applies at lower ranks.
A, B, C, E = G = [
    s.Poly(s.interpolate([(k, v[i]) for k, v in samples.items()], m), m, domain=s.ZZ)
    for i in range(4)
]
for i, p in enumerate(G):
    print(f"[y^{3-i}] R, ascending m:", p.all_coeffs()[::-1])

# Independent constant-term check: chi(t)=m^7 P_K34((t-1)/m).
q = s.symbols("q")
chrom = sum(c * s.ff(q, j) * (q-j)**4 for j, c in [(1, 1), (2, 3), (3, 1)])
assert s.cancel(A.as_expr() + m**7 * chrom.subs(q, -1/m)) == 0
assert all(p.eval(8) == H(J, 8)[i] - sum(
    comb(6-2*j, i-j) * G[j].eval(8) for j in range(i))
    for i, p in enumerate(G))

D = B**2*C**2 - 4*A*C**3 - 4*B**3*E - 27*A**2*E**2 + 18*A*B*C*E
intervals = D.intervals(eps=s.Rational(1, 1000))
shifted = D.shift(1).all_coeffs()
print("Disc degree, Disc(1), leading coefficient:", D.degree(), D.eval(1), D.LC())
print("Disc real-root isolators with multiplicities:", intervals)
print("Disc(1+u): number of coefficients and minimum:", len(shifted), min(shifted))

# Look for a shorter certificate: uniform sign separators for the cubic.
gs = [p.shift(1) for p in G]
print("minimum coefficient of each cubic coefficient at m=1+u:",
      [min(p.all_coeffs()) for p in gs])
separators = {}
for a in range(1, 201):
    value = sum(((-a)**(3-i) * p for i, p in enumerate(gs)), s.Poly(0, m))
    sign = 1 if min(value.all_coeffs()) > 0 else -1 if max(value.all_coeffs()) < 0 else 0
    if sign == -1 and -1 not in separators:
        separators[-1] = -a
    if sign == 1 and -1 in separators:
        separators[1] = -a
        break
print("uniform separators {sign: y} for m>=1:", separators)

tests = {1}
for (lo, hi), mult in intervals:
    for t in (lo, hi):
        tests.update(max(1, int(s.floor(t)) + j) for j in (0, 1))
for k in sorted(tests):
    if D.eval(k) < 0:
        print("COUNTEREXAMPLE m, H ascending x, Disc(R):", k, H(J, k), D.eval(k))
        break
else:
    print("No admissible integer in a negative-discriminant interval.")
```
