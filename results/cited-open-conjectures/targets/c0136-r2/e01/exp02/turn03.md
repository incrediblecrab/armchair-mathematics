```python
from fractions import Fraction as Q
from math import comb, factorial

# KdV table: A(g,t,z) = <tau_0^z tau_2^t tau_(3g-2+z-t)>_g.
# Only the z=2 rows of older genera occur in the separating term.
T = 125
def genus_zero(z, t):
    n, d = z+t+1, z-t-2
    return Q(factorial(n-3), 2**t * factorial(d)) if n >= 3 and d >= 0 else Q(0)

two = [[genus_zero(2, t) for t in range(T+1)]]
prev4 = [genus_zero(4, t) for t in range(T+1)]
splits = [[(h, 3*h-1, comb(t, 3*h-1)) for h in range(1, (t+1)//3+1)]
          for t in range(T+1)]

def v5(n):
    assert n
    e = 0
    while n % 5 == 0:
        n //= 5
        e += 1
    return e

def mod5(x):
    return x.numerator * pow(x.denominator, -1, 5) % 5

for g in range(1, 2*T+1):
    row = [Q(0)] * (T+1)
    row[0] = Q(1, 24**g * factorial(g))
    for t in range(1, min(T, 3*g-2)+1):
        rhs = prev4[t] / 12
        for h, l, ways in splits[t]:
            rhs += ways * two[h][l-1] * two[g-h][t-l]
        row[t] = rhs / (2*g+t) - t*(2*g+t-2)*row[t-1]

    if g in (10, 50, 250):
        q = g//2
        I = row[q]
        scaled = 5**q * I
        print("g, q, d =", g, q, 5*q-2,
              "; v5(denom I) =", v5(I.denominator),
              "; scaled numerator, denominator mod 5 =", scaled.numerator % 5, scaled.denominator % 5,
              "; scaled residue =", mod5(scaled),
              "; Hodge exponent =", q + v5(factorial(q)), flush=True)
        print("5^q (I - 1/640^q) mod 5 =", mod5(scaled - Q(1, 128**q)), flush=True)

    for z in range(1, 5):
        old = row
        row = [Q(0)] * (T+1)
        for t in range(min(T, 3*g-2+z)+1):
            if 3*g-2+z-t > 0:
                row[t] = old[t]
            if t:
                row[t] += t*(2*g+z+t-3)*old[t-1]
        if z == 2:
            two.append(row)
    prev4 = row
```
