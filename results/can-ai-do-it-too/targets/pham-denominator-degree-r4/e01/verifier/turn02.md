```python
from collections import Counter
from math import comb
import sympy as sp

S, L = "100", "1000"
P = (S+L)*2 + (L+S)*2
p = len(P)
rotations = {P[i:] + P[:i] for i in range(p)}
assert len(rotations) == p == 28

x = sp.symbols("x")
X = sp.Poly(x, x, domain=sp.ZZ)
one, zero = X**0, 0*X

def transfer(tab, sizes):
    # Insert copies of size v into words on strictly larger sizes.
    # A run of v may start at the head if v is initially legal, or
    # immediately after an occurrence of v+1 or v+2.
    for multiplicity, head_legal in sizes:
        out = {}
        for (u2, u1), weight in tab.items():
            slots = u2 + u1 + int(head_legal)
            for j in range(1 + (multiplicity if slots else 0)):
                ways = comb(slots+j-1, j) if j else 1
                key = (u1, j)
                out[key] = out.get(key, zero) + weight * (ways * X**j)
        tab = out
    return tab

# Independently compute the *whole-period* continuation from ordinary
# staircase partitions, without prescribing either short-block transfer
# or assuming the conjectured denominator or the theorem's degree bound.
A = B = zero
periods = set()
for b in sorted(rotations):
    bits = tuple(map(int, b*6))
    m = len(bits)
    lam = tuple(v for i, bit in enumerate(bits, 1) if (v := m-i+bit) > 0)
    counts = Counter(lam)
    def sizes(lo, hi):
        return [(counts[m-h], m-h >= len(lam)-1) for h in range(lo, hi+1)]

    cut = next(h for h in range(3, p+3) if (b*3)[h-2:h-2+p] == P)
    prefix = transfer({(0, 0): one}, sizes(0, cut))
    assert set(prefix) == {(0, 0), (0, 1)}
    A += prefix[0, 0]
    B += prefix[0, 1]

    block = sizes(cut+1, cut+p)
    assert block == sizes(cut+p+1, cut+2*p)
    assert transfer({(0, 0): one}, block) == {(0, 0): one}
    live = transfer({(0, 1): one}, block)
    assert set(live) == {(0, 0), (0, 1)}
    periods.add((live[0, 0], live[0, 1]))

(death, restart), = periods
# Every finite word is counted at its first dead cut. A live cut renews
# after one period. The root-summed walk series counts levels cumulatively.
rawQ = one - restart
rawN = (one-X) * (A*rawQ + B*death)
g = rawN.gcd(rawQ)
N, Q = rawN.exquo(g), rawQ.exquo(g)
if Q.nth(0) == -1:
    N, Q = -N, -Q
assert Q.nth(0) == 1 and N.gcd(Q) == one
print("whole-period live return:", sp.factor(restart.as_expr()))
print("raw denominator degree, cancelled factor:", rawQ.degree(), g.as_expr())
print("reduced degrees (num, den):", N.degree(), Q.degree())
print("N, ascending:", N.all_coeffs()[::-1])
print("Q, ascending:", Q.all_coeffs()[::-1])
```
