```python
from fractions import Fraction as Q
from math import comb, factorial

primes = (7, 11, 13)
genus = {p: p * (p - 1) // 2 + 1 for p in primes}
H = max(genus.values())

# G[m][h] is the genus-h coefficient after multiplying the ordinary
# all-ones m-point series by exp(-m*t/24), with t tracking genus.
G = {1: [Q(1)] + [Q(0)] * H}
for m in range(2, max(primes) + 1):
    row = []
    splits = []
    for j in range(1, m // 2 + 1):
        k = m - j
        orders = 1 if j == k else 2
        weight = Q(orders * comb(m, j) * j**2 * k**2, 2 * m)
        splits.append((weight, G[j], G[k]))
    for h in range(H + 1):
        rhs = Q(m**3 - m, 12) * row[h - 1] if h else Q(0)
        for weight, left, right in splits:
            rhs += weight * sum(left[a] * right[h - a] for a in range(h + 1))
        row.append(rhs / (2 * h + m - 1))
    G[m] = row

# Dijkgraaf's normalized two-point function at (1,1).
assert all(G[2][h] == Q(factorial(h), 2 * factorial(2*h + 1))
           for h in range(H + 1))

def strip_p(n, p):
    assert n != 0
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e, n

for p in primes:
    g = genus[p]
    d = 1 + 3 * (p - 1) // 2
    assert p * d == 3 * g - 3 + p
    # Undo the normalization before extracting the coefficient of t^g.
    S = sum(Q(p**k, 24**k * factorial(k)) * G[p][g - k]
            for k in range(g + 1))
    a, u = strip_p(S.numerator, p)
    b, v = strip_p(S.denominator, p)
    scaled = p**(p + 1) * S
    assert scaled.denominator % p != 0
    residue = scaled.numerator * pow(scaled.denominator, -1, p) % p
    print(f"p={p} g={g} d={d} S={S}")
    print(f"v_p(S)={a-b}  unit(S) mod p={u * pow(v, -1, p) % p}"
          f"  p^(p+1)*S mod p={residue}", flush=True)
```
