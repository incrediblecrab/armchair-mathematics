```python
from fractions import Fraction as R
from math import gcd, prod
from sympy import primerange

N = 44
limit = 127
target = R(89, 325)
fields = set()
for p in map(int, primerange(3, limit + 1)):
    q = p
    while q <= limit:
        if q % 4 == 3:
            fields.add(q)
        q *= p

def from_log_derivative(b):
    a = [R(1)]
    for n in range(1, len(b)):
        a.append(sum(b[k] * a[n-k] for k in range(1, n+1)) / n)
    return a

rows = []
for q in sorted(fields):
    # H = F_q(t)^(q-1) F_(q^2)(t^2)^(q(q-1)/2) / (1-t).
    h = from_log_derivative([0] + [
        1 - R(q**gcd(k, 2) - 1, q**k - 1) for k in range(1, N+1)
    ])
    M = (q*q - 1)//4
    c = from_log_derivative([0] + [
        -R(M, q**(4*k) - 1) for k in range(1, N//4+1)
    ])
    for d in range(4, N+1, 8):
        if gcd(d, q-1) != 2 or (d, q) == (4, 3):
            continue
        gl = h[d] + h[d-1]
        delta = gl + c[d//4]
        order = q**(d*(d-1)//2) * prod(q**i-1 for i in range(2, d+1)) // 2
        D = delta * order
        assert D.denominator == 1 and c[d//4] < 0
        if d == 4:
            # Independent SL count: irreducible quartic or cubic plus linear.
            assert delta == R(q*q-1, 4*(q*q+1)) + R(q*(q+1), 3*(q*q+q+1))
        if (d, q) in {(4, 7), (12, 3)} or delta < target:
            print((d, q), "GL", gl, "correction", c[d//4], "delta", delta,
                  "D", int(D), "order", order, "325D-89|G|", int(325*D-89*order))
        rows.append((delta, d, q))

print("pairs", len(rows), "strict hits", sum(v < target for v, d, q in rows))
v, d, q = min(rows)
print("grid minimum", (d, q), "delta", v, "gap", v-target)
for d in sorted({d for _, d, _ in rows}):
    v, _, q = min(row for row in rows if row[1] == d)
    print("d", d, "minimizing q", q, "floor(10^9 delta)", 10**9*v.numerator//v.denominator)
```
