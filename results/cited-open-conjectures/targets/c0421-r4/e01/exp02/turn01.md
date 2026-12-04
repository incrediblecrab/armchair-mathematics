```python
from fractions import Fraction
from math import prod
from sympy import nextprime
import numpy as np

def terminal(p):
    m = (p - 1) // 2
    i = np.arange(1, m + 1, dtype=np.int64)
    nonsquare = np.ones(p, dtype=bool)
    nonsquare[0] = False
    nonsquare[i * i % p] = False
    c = np.flatnonzero(nonsquare).astype(np.int64)
    assert len(c) == m

    fac = [1] * p
    ifac = [1] * p
    for j in range(1, p):
        fac[j] = fac[j - 1] * j % p
    ifac[-1] = pow(fac[-1], -1, p)
    for j in range(p - 1, 0, -1):
        ifac[j - 1] = ifac[j] * j % p

    # Rodrigues coefficients of Q_m in descending order.
    scale = pow(2, -m, p)
    coeff = [(-1 if k & 1 else 1) * scale * fac[2*m - 2*k]
             * ifac[k] * ifac[m-k] * ifac[m-2*k] % p
             for k in range(m // 2 + 1)]
    assert sum(coeff) % p == 1
    y = np.zeros_like(c)
    for a in coeff:
        y = (y * c + a) % p

    # X^m+1 splits simply at c, so these roots give the monic gcd
    # exactly in factored form, and the complementary roots give the quotient.
    d_roots = c[y == 0]
    return Fraction(len(d_roots), m), p, d_roots, c[y != 0], y[y != 0]

def witness_product(p, c):
    m = (p - 1) // 2
    assert pow(c, m, p) == p - 1
    # Independent check: expand (1-2cz+cz^2)^m modulo (p,z^(m+1)).
    # Each integer convolution entry is at most (m+1)(p-1)^2.
    assert (m + 1) * (p - 1)**2 < 2**63
    def mul(a, b):
        return np.convolve(a, b)[:m+1] % p
    a = np.array([1], dtype=np.int64)
    b = np.array([1, -2*c % p, c], dtype=np.int64)
    e = m
    while e:
        if e & 1:
            a = mul(a, b)
        e >>= 1
        if e:
            b = mul(b, b)
    assert len(a) == m + 1 and np.all(a != 0)
    # [z^r] = c^ceil(r/2) Q_r(c); remove the scaling from the product.
    exponent = ((m + 1) // 2) * ((m + 2) // 2)
    result = pow(c, -exponent, p)
    for v in a:
        result = result * int(v) % p
    return result

def lower_ranks(record):
    _, p, d_roots, c, terminal_values = record
    m = (p - 1) // 2
    prev, cur = np.ones_like(c), np.ones_like(c)  # Q_0, Q_1
    first_zero = np.full_like(c, -1)
    for r in range(1, m):
        inv = pow(r + 1, -1, p)
        alpha, beta = (2*r + 1) * inv % p, r * inv % p
        factor = c if r & 1 else 1
        prev, cur = cur, (alpha * factor * cur - beta * prev) % p
        if r + 1 < m:
            first_zero[(first_zero < 0) & (cur == 0)] = r + 1
    assert np.array_equal(cur, terminal_values)
    survivors = c[first_zero < 0]
    print(p, m, len(d_roots), len(c) - len(survivors), len(survivors),
          (int(survivors[0]), witness_product(p, int(survivors[0])))
          if len(survivors) else "COUNTEREXAMPLE", flush=True)
    if not len(survivors):
        print("certificate (c,zero rank):",
              sorted([(int(x), m) for x in d_roots] +
                     list(zip(map(int, c), map(int, first_zero)))), flush=True)

print("p m deg(D) quotient_roots_with_lower_zero survivors (least_survivor, product_Q_0_through_Q_m_mod_p)")
for b in (11, 12, 13, 14):
    records = []
    p = 2**b
    for _ in range(64):
        p = int(nextprime(p))
        records.append(terminal(p))
    print("band", b, "prime range", records[0][1], records[-1][1], flush=True)
    records.sort(key=lambda t: (-t[0], t[1]))
    for record in records[:4]:
        lower_ranks(record)
```
