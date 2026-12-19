```python
from functools import cache
from math import comb, gcd, lcm
import sympy as S

def partitions(n, cap):
    if n == 0:
        yield ()
    for i in range(min(n, cap), 0, -1):
        for tail in partitions(n-i, i):
            yield (i,) + tail

types = sorted(partitions(6, 6), key=lambda p: (len(p), p), reverse=False)

@cache
def fixed(cycles, capacities):
    if not cycles:
        return int(not any(capacities))
    j = cycles[0]
    return sum(fixed(cycles[1:], capacities[:i] + (v-j,) + capacities[i+1:])
               for i, v in enumerate(capacities) if v >= j)

# Columns are characters on ordered block partitions, i.e. S6/Young subgroups.
# They are an integral basis of R(S6) by the unitriangular Kostka matrix.
Y = S.Matrix([[fixed(mu, lam) for lam in types] for mu in types])
print("class and column order:", types)
print("Young matrix:", Y.tolist())
x = S.symbols("x")
for d in (1, 2, 3, 6):
    # x=ab, d=gcd(6,a,b); precisely the positive multiples of d^2 occur.
    V = S.Matrix([(comb(2*len(p)-2, len(p)-1)-p.count(1)) *
                  gcd(*p)*gcd(gcd(*p), d)*x**(len(p)-1) for p in types])
    coeff = [S.Poly(v, x) for v in Y.inv()*V]
    D = lcm(*(int(c.q) for q in coeff for c in q.all_coeffs()))
    C = [[int(D*q.nth(i)) for i in range(6)] for q in coeff]

    def at(row, n, k=0):
        return sum(row[j]*comb(j,k)*n**(j-k) for j in range(k,6))

    # Nonnegative coefficients after the shift x=N+y certify positivity forever.
    N = 1
    while any(at(row,N,k) < 0 for row in C for k in range(6)):
        N += 1
    period = lcm(D, d*d)
    residues = [n for n in range(0,period,d*d)
                if all(at(row,n) % D == 0 for row in C)]
    hard = []
    for n in range(d*d, N, d*d):
        vals = [at(row,n) for row in C]
        if all(v % D == 0 for v in vals) and min(vals) < 0:
            hard.append((n,[v//D for v in vals]))
    print("d, denominator, shift, period, number of integral residues:",
          d,D,N,period,len(residues))
    print("first integral residues:",residues[:15])
    print("all realizable integral cases not certified by Young orbits:",hard)
    print("scaled coefficients, ascending powers:",C)
```
