```python
from math import gcd
from fractions import Fraction
import numpy as np
from sympy import integer_nthroot

fields = ("pairs", "primitive", "modular", "primitive_modular",
          "primitive_with_2q_le_D_le_B", "tested", "tested_with_D_le_B",
          "ties", "wins")
counts = dict.fromkeys(fields, 0)
best_num, best_den, best = 0, 1, None
wins = []

def seventh_mod(v, m):
    # v <= 5*4096, m <= 2^48: v^4 and (m-1)*v fit signed int64.
    y = (v * v) ** 2 % m
    for _ in range(3):
        y = y * v % m
    return y

for q in range(2, 4097):
    m, Q = q**4, q**7
    L = int(integer_nthroot((q**15 - 1) // 4, 10)[0])
    B = int(integer_nthroot(q**8 - 1, 3)[0])
    assert 4*L**10 < q**15 <= 4*(L+1)**10
    assert B**3 < q**8 <= (B+1)**3

    r = np.arange(1, q+1, dtype=np.int64)
    unit = np.gcd(r, q) == 1
    blocks, tail = divmod(L-q, q)
    counts["pairs"] += L-q
    counts["primitive"] += blocks*int(unit.sum()) + int(unit[:tail].sum())

    # F(h) = (r+h*q)^7 mod q^4 has fourth difference zero.
    x, y, z, t = (seventh_mod(r+h*q, m) for h in range(1, 5))
    dx = (y-x) % m
    ddx = (z-2*y+x) % m
    dddx = (t-3*z+3*y-x) % m

    for h in range(1, blocks + bool(tail) + 1):
        w = q if h <= blocks else tail
        v = x[:w]
        if q <= 80:
            assert v.tolist() == [pow(h*q+j, 7, m) for j in range(1, w+1)]
        hit = (v <= B) | (v >= m-B)
        counts["modular"] += int(np.count_nonzero(hit))
        indices = np.flatnonzero(hit & unit[:w]).tolist()
        counts["primitive_modular"] += len(indices)
        for i in indices:
            p = h*q+i+1
            A = p**7
            assert A % m == int(v[i])
            k = (A + Q//2) // Q
            T = k*Q
            d = A-T
            D = abs(d)
            if D < 2*q:
                continue
            counts["primitive_with_2q_le_D_le_B"] += int(D <= B)
            if k < 2 or gcd(p, k) != 1 or integer_nthroot(k, 7)[1]:
                continue
            counts["tested"] += 1
            counts["tested_with_D_le_B"] += int(D <= B)
            M, P = min(A, T), D*p*k*q
            num, den = M*M, P**3
            if num*best_den > best_num*den:
                best_num, best_den, best = num, den, (p, q, k, d, M, P)
            counts["ties"] += int(num == den)
            if num > den:
                # Exact Legendre certificate of convergence.
                assert (2*p*q-1)**7 < k*(2*q*q)**7 < (2*p*q+1)**7
                counts["wins"] += 1
                wins.append((p, q, k, d, M, P, num, den))

        x += dx
        x -= (x >= m)*m
        dx += ddx
        dx -= (dx >= m)*m
        ddx += dddx
        ddx -= (ddx >= m)*m

    if q in (256, 1024, 2048, 4096):
        print("through q =", q, counts.copy(), flush=True)

print("largest tested R (without requiring convergence):",
      Fraction(best_num, best_den), "(p,q,k,d,M,P):", best)
print("certified wins (p,q,k,d,M,P,M^2,P^3):", wins)
```
