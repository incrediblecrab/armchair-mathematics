```python
from collections import Counter
from itertools import product
from math import comb
import sympy as sp

# Inclusion-exclusion for four counts summing to 2q with caps
# (q-1-d, q-1, q-1, q-1).
def c3(n):
    return n * (n - 1) * (n - 2) * sp.Rational(1, 6)

def F(q, d):
    return (c3(2*q + 3) - c3(q + d + 3) - 3*c3(q + 3)
            + 3*c3(d + 3) + 3)

Q, H = sp.symbols("q d", integer=True)
B = F(Q, 0) + F(Q, H) - Q**3
worst = sp.factor(B.subs(H, (Q - 5)/2))
print("Full simplex target count:", sp.factor(F(Q, 0)))
print("Worst retained-simplex margin:", worst)
assert sp.expand(worst - 11*(Q - 3)*(Q - 1)/8) == 0

def lower(q, D, length, retain=None):
    # Counts in order: origin, e1, e2, e3, u.
    m = (q-1, q-1-D, q-1, q-1, D+4)
    w = [[comb(cap, i) for i in range(cap+1)] for cap in m]
    out = Counter()
    aa = range(1 if retain == "u" else m[1]+1)
    hh = range(1 if retain == "e1" else m[4]+1)
    for a, b, c, h in product(aa, range(q), range(q), hh):
        z = length - a - b - c - h
        if 0 <= z < q:
            key = ((a+h) % q, (b+h) % q, (c+h) % q)
            out[key] += w[0][z]*w[1][a]*w[2][b]*w[3][c]*w[4][h]
    return out

def upper(q, length):
    # Base (2,1,3); frame columns (1,1,1), (1,2,1), (1,1,2), det=1.
    w = [comb(q-1, i) for i in range(q)]
    out = Counter()
    for a, b, c in product(range(q), repeat=3):
        z = length - a - b - c
        if 0 <= z < q:
            t = a+b+c
            key = ((2*length+t) % q, (length+t+b) % q, (3*length+t+c) % q)
            out[key] += w[z]*w[a]*w[b]*w[c]
    return out

def matches(lo, up, q):
    overlap = indexed = 0
    for (a, b, c), count in up.items():
        other = lo.get((-a % q, -b % q, -c % q), 0)
        overlap += bool(other)
        indexed += count * other
    return overlap, indexed

print("q D kept B actual_overlap retained_indexed N_q full_N_4q")
for q, Ds in [(5, [0]), (7, range(3)), (9, range(5)), (25, [0, 10, 20])]:
    up = [upper(q, j*q) for j in range(5)]
    for D in Ds:
        keep = "e1" if q-1-D >= D+4 else "u"
        d = min(D, q-5-D)
        retained = lower(q, D, 2*q, keep)
        lo = [lower(q, D, j*q) for j in range(5)]
        assert len(retained) == F(q, d) and len(up[2]) == F(q, 0)
        margin = len(retained) + len(up[2]) - q**3
        overlap, restricted = matches(retained, up[2], q)
        # Last coordinate forces the number of upper terms to be a multiple of q.
        nq = sum(matches(lo[1-j], up[j], q)[1] for j in range(2))
        n4q = sum(matches(lo[4-j], up[j], q)[1] for j in range(5))
        assert nq == 0 and 0 < margin <= overlap <= restricted <= n4q
        print(q, D, keep, margin, overlap, restricted, nq, n4q)
```
