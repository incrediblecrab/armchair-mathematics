```python
from fractions import Fraction as F
from math import gcd
from sympy import divisors, factorint, totient

target = F(89, 325)

def screen(q, N):
    h = q + 1
    delta = [F(0) for _ in range(N + 1)]
    parts = {}
    for r in map(int, divisors(h)):
        b = [F(0)]
        for j in range(1, N + 1):
            c = (F(h * (j % r == 0), q**j + 1) if j % 2 else
                 F((q*q - 1) * (j % (2*r) == 0), q**j - 1))
            b.append(int(r == 1) + F((-1)**(j+1) * (j % r == 0), h**(j-1)) - c)
        a = [F(1)]
        for k in range(1, N + 1):
            a.append(sum(b[j] * a[k-j] for j in range(1, k+1)) / k)
        parts[r] = a
        weight = int(totient(r))
        for n in range(1, N + 1):
            delta[n] += weight * a[n]
    return delta, parts

rows = []
fields = [q for q in range(2, 129) if len(factorint(q)) == 1]
for q in fields:
    N = 64 if q <= 9 else 24
    delta, parts = screen(q, N)
    su_order = 1
    for n in range(2, N + 1):
        su_order *= q**(n-1) * (q**n - (-1)**n)
        psu_order = su_order // gcd(n, q+1)
        assert 0 <= delta[n] <= 1 and (psu_order * delta[n]).denominator == 1
        if (n, q) not in {(2, 2), (2, 3), (3, 2)}:
            rows.append((delta[n], n, q))
    if q <= 9:
        small = [(d, n) for d, n, field in rows if field == q and n >= 3]
        print("q =", q, "minimum (delta,n) for n>=3:", min(small),
              "floor(10^6 a_1(40)):", (10**6 * parts[1][40]) // 1)
    if q == 2:
        print("q=2 (n, a_1(n), 2a_3(n), delta):")
        for n in (3, 4, 5, 6, 9):
            print(n, parts[1][n], 2*parts[3][n], delta[n])
        assert delta[6] == F(4453, 10395)
    if q == 3:
        assert delta[3] == F(39, 112)

print("fields:", len(fields), "simple actions:", len(rows),
      "at or below target:", sum(d <= target for d, n, q in rows))
print("lowest six (delta,n,q):", sorted(rows)[:6])
print("minimum n>=3 and its gap:", min(t for t in rows if t[1] >= 3),
      min(d for d, n, q in rows if n >= 3) - target)
print("uniform tail allowance for q<=9, n>40:", 10 * 3**6 * F(2, 3)**41)
```
