```python
from fractions import Fraction as F
from math import gcd
from sympy import primerange

N = 40
target = F(89, 325)
qs = set()
for p in primerange(2, 129):
    q = int(p)
    while q <= 128:
        qs.add(q)
        q *= int(p)

def coefficients(B):
    c = [F(1)]
    for k in range(1, len(B)):
        c.append(-sum(B[j] * c[k-j] for j in range(1, k+1)) / k)
    return c

rows = {}
for q in sorted(qs):
    C = {}
    phi = {}
    for r in range(1, N+1):
        if (q-1) % r:
            continue
        phi[r] = sum(gcd(i, r) == 1 for i in range(1, r+1))
        B = [F(0)]
        for j in range(1, N+1):
            s = gcd(j, 2)
            B.append(F(q**s-1, q**j-1) if (j//s) % r == 0 else F(0))
        C[r] = coefficients(B)
    sl_order = 1
    for d in range(2, N+1):
        sl_order *= q**(d-1) * (q**d-1)
        if d < 4:
            continue
        h = gcd(d, q-1)
        v = 2*sum(C[1][:d]) + sum(phi[r]*c[d] for r,c in C.items() if h % r == 0)
        assert 0 <= v <= 1 and (sl_order//h) % v.denominator == 0
        rows[d,q] = v

assert rows[6,2] == F(5374,13671)
# Independent SL_6(3) count by factor degrees: (6), (5,1), (3,3).
# Eight irreducible cubics, four per norm. For a repeated cubic both
# the semisimple class and the length-two primary block contribute.
parts = (F(56,364), F(48,242),
         12*F(2,26**2) + 8*(F(2,728*702) + F(2,702)))
assert sum(parts) == rows[6,3]
print("SL_6(3) pattern masses and total:", *parts, sum(parts))
print("fields:", len(qs), "actions:", len(rows), "at or below target:",
      sum(x <= target for x in rows.values()))
for lo in (4, 6):
    v = min(x for (d,q),x in rows.items() if d >= lo)
    print("minimum for d >=", lo, v, "attained at",
          [k for k,x in rows.items() if k[0] >= lo and x == v],
          "excess", v-target)
for q in (2,3,4,5,7,16,127):
    v,d = min((rows[d,q],d) for d in range(6,N+1))
    print("q =", q, "minimum at d =", d, "floor(10^9 delta_min) =",
          (10**9*v).__floor__(), "floor(10^9 delta_40) =", (10**9*rows[N,q]).__floor__())
print("delta(8,3), where the order-two determinant character contributes:", rows[8,3])

# Exact comparison series for a possible bound uniform in d and q.
# L_j is a lower bound for every determinant's normalized logarithmic
# coefficient after deleting the linear and quadratic factors.
L = [F(0)] + [1-F(2**gcd(j,2), 2**j) for j in range(1,N+1)]
a = coefficients([-v for v in L])
print("comparison series a_0,...,a_6:", *a[:7])
assert all(v == F(3,16) for v in a[4:])
assert all(v >= a[d]+a[d-1] for (d,q),v in rows.items())
```
