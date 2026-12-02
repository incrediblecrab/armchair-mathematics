```python
from fractions import Fraction as F
from math import gcd, prod

N = 60
bound = F(89, 325)

def mul(a, b):
    c = [F(0)] * (N + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(min(len(b), N + 1 - i)):
                if b[j]:
                    c[i + j] += x * b[j]
    return c

def power(a, k):
    r = [F(1)]
    while k:
        if k & 1:
            r = mul(r, a)
        k //= 2
        if k:
            a = mul(a, a)
    return r

def P(Q, step):
    a = [F(0)] * (N + 1)
    a[0] = F(1)
    for j in range(1, N // step + 1):
        a[step*j] = -a[step*(j-1)] / (Q**j - 1)
    return a

rows = []
for q in (3, 7, 11):
    linear = power(P(q, 1), q - 1)
    quadratic = power(P(q*q, 2), (q*q - q)//2)
    ordinary = mul([1] + [2]*N, mul(linear, quadratic))
    correction = power(P(q**4, 4), (q*q - 1)//4)
    field = []
    for n in range(4, N + 1, 8):
        if gcd(n, q - 1) != 2:
            continue
        delta = ordinary[n] + correction[n]
        order = q**(n*(n-1)//2) * prod(q**i-1 for i in range(2, n+1)) // 2
        count = delta * order
        assert count.denominator == 1 and 0 < count < order
        field.append((delta, n, q, ordinary[n], correction[n], int(count), order))
    rows.extend(field)
    print("q =", q, "  (n, delta rounded for trend):",
          [(r[1], f"{float(r[0]):.10f}") for r in field])
    print("  minimizing n by exact comparison:", min(field)[1])

calibration = next(r[0] for r in rows if r[1:3] == (4, 3))
assert calibration == F(33, 65)
m, n, q, ordinary, correction, count, order = min(rows)
print("calibration:", calibration)
print("pairs tested:", len(rows), "below:", sum(r[0] < bound for r in rows),
      "equal:", sum(r[0] == bound for r in rows))
print("minimizers:", [(r[1], r[2]) for r in rows if r[0] == m])
print("exact minimum:", m, "exact gap above bound:", m - bound)
print("ordinary term:", ordinary, "signed correction:", correction)
print("derangements:", count, "PSL order:", order)
print("largest loss from determinant conditioning:",
      max((-r[4], r[1], r[2]) for r in rows))
```
