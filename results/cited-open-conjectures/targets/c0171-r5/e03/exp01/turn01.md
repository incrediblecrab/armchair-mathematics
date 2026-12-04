```python
from fractions import Fraction as Q
from math import isqrt, floor, ceil
import sympy as s

x = s.symbols("x", positive=True)
M = x**2 / 2
alpha, beta = 2/(x+2), (2*s.sqrt(2)-2)/x
for k, M0 in [(3, 3), (7, 9)]:
    # A hit with c-1 <= k requires (M+2k)*alpha + M*beta < k+2.
    f = s.sqrt(2)*x - 2 + 4*(k+1)/(x+2)
    assert s.simplify((M+2*k)*alpha + M*beta - f) == 0
    x0 = s.sqrt(2*M0)
    margin = s.radsimp(f.subs(x, x0) - (k+2))
    assert margin.is_positive and s.diff(f, x).subs(x, x0).is_positive
    assert s.diff(f, x, 2).is_positive
    print(f"c <= {k+1}, M >= {M0}: cutoff margin =", margin)

def coeff(d):
    a = 2/(s.sqrt(2*d)+2)
    return 1-a-(2-s.sqrt(2))/s.sqrt(d), 1-2*a

A4, B4 = coeff(4)
# After using the outside-vertex bound on c, t=2 maximizes the
# leaf contribution; the margin h-U then increases for h >= 2.
assert A4.is_positive and s.simplify(3*B4-A4).is_positive
assert s.simplify(2*A4-B4-(s.sqrt(2)-1)) == 0
slope = s.simplify(1-3*B4)
margin2 = s.simplify(2 - (s.sqrt(2)-1 + 9*B4))
assert slope.is_positive and margin2.is_positive
print("degree <= 4: margin at h=2 =", margin2, "; slope =", slope)

# Rational enclosures, not floating-point comparisons. Each radical
# endpoint is certified by an integer square.
S = 10**12
def root(d):
    v = d*S*S
    p = isqrt(v)
    return Q(p,S), Q(p + (p*p < v),S)

s2l, s2u = root(2)
rows = []
for d in range(5, 9):
    dl, du = root(d)
    xl, xu = root(2*d)
    al, au = 2/(xu+2), 2/(xl+2)
    bl, bu = (2-s2u)/du, (2-s2l)/dl
    Al, Au, Bl, Bu = 1-au-bu, 1-al-bl, 1-2*au, 1-2*al
    for c in range(5, 9):
        for t in range(9):
            J = max(t-2, d-2, (c+d-2)//(d-1) + max(0,t-2)-1)
            lo, hi = Al*t+Bl*(c-1)-J, Au*t+Bu*(c-1)-J
            rows.append((lo, hi, c, d, t, J))

def report_max(label, group):
    winner = max(group, key=lambda row: row[0])
    lo, hi, c, d, t, J = winner
    assert max(row[1] for row in group if row != winner) < lo <= hi < 0
    A, B = coeff(d)
    gap = s.expand(s.radsimp(t*A+(c-1)*B-J))
    print(label, "cases =", len(group), "(c,Delta,t,J) =", (c,d,t,J),
          "max(U-J) =", gap,
          "enclosure /1000 =", (floor(1000*lo), ceil(1000*hi)))

for c in range(5, 9):
    report_max(f"rank {c}", [row for row in rows if row[2] == c])
report_max("overall", rows)
```
