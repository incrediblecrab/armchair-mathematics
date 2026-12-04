```python
from fractions import Fraction
from math import comb, factorial
from tempfile import NamedTemporaryFile
import gzip

import numpy as np
from sympy import prevprime

N, J, degree = 512, 48, 560
facts = [factorial(n) for n in range(degree + 1)]
U = [[1] + [0] * N, [1] * (N + 1)] + [[0] * (N + 1) for _ in range(J - 1)]
idx = np.arange(1, degree + 1, dtype=np.int64)
M, p, prime_count = 1, 2**26, 0

while M <= facts[N]:
    p = int(prevprime(p))
    assert p > degree and (degree + 1) * (p - 1)**2 < 2**63
    fact2 = np.array([(f % p)**2 % p for f in facts[:N + 1]], dtype=np.int64)
    cur = np.empty(degree + 1, dtype=np.int64)
    a = pow(facts[degree] % p, -1, p)
    for r in range(degree, -1, -1):
        cur[r] = a * a % p
        a = a * r % p
    prev = np.array([1], dtype=np.int64)
    inv_M = pow(M, -1, p)

    for j in range(1, J):
        d = len(cur) - 1
        deriv = idx[:d] * cur[1:] % p
        radial = idx[:d] * deriv % p
        rhs = np.convolve(cur[:d], radial)[:d]
        rhs[1:] -= np.convolve(deriv, deriv)[:d - 1]
        q = rhs % p
        if j > 1:
            # Divide by F_{j-1}, whose constant coefficient is 1.
            den = prev[1:d][::-1].copy()
            for i in range(1, d):
                q[i] = (int(q[i]) - int(q[:i] @ den[-i:])) % p
        assert q[0] == 1 and len(q) >= N + 1
        rem = (q[:N + 1] * fact2 % p).tolist()
        U[j + 1] = [
            x + M * (((y - x) * inv_M) % p)
            for x, y in zip(U[j + 1], rem)
        ]
        prev, cur = cur, q

    M *= p
    prime_count += 1

assert all(U[2][n] == comb(2*n, n) // (n + 1) for n in range(N + 1))
for n in range(N + 1):
    assert all(U[j - 1][n] <= U[j][n] <= facts[n] for j in range(1, J + 1))
    if n <= J:
        assert U[n][n] == facts[n]
        if n:
            assert U[n - 1][n] == facts[n] - 1

def P(n, j):
    return U[j][n] - U[j - 1][n]

eligible = tested = zero = negative = 0
events = []
best = None
for n in range(121, 255):
    for h in range(1, J - 2):
        if not (h + 2)**2 <= 4*n <= (h + 8)**2:
            continue
        eligible += 1
        if not (P(n, h) >= P(n, h + 1) and P(n + 1, h) < P(n + 1, h + 1)):
            continue
        local = []
        for m in (n, n + 1):
            for j in range(h - 1, h + 3):
                a, b, c = (P(m, k) for k in (j - 1, j, j + 1))
                gap = b*b - a*c
                tested += 1
                zero += gap == 0
                negative += gap < 0
                if gap < 0:
                    print("COUNTEREXAMPLE m,j,a,b,c,gap:", m, j, a, b, c, gap)
                local.append((Fraction(a*c, b*b), m, j))
        ratio, m, j = max(local)
        events.append((n, h, m, j, (10**12 * ratio).__floor__()))
        if best is None or ratio > best[0]:
            best = (ratio, m, j, n, h)

print("CRT primes, product bits, 512! bits:", prime_count, M.bit_length(), facts[N].bit_length())
print("eligible pairs, reversals, gaps, zero, negative:", eligible, len(events), tested, zero, negative)
print("events (n,h, maximizing size,center, floor(10^12 ratio)):", events)
if best is not None:
    ratio, m, j, n, h = best
    print("global maximum (size,center; reversal n,h):", m, j, n, h)
    print("three masses:", *(P(m, k) for k in (j - 1, j, j + 1)), sep="\n")
    print("floor(10^30 maximum ratio):", (10**30 * ratio).__floor__())

with NamedTemporaryFile(prefix="lis_cumulative_", suffix=".tsv.gz", dir=".", delete=False) as raw:
    with gzip.open(raw, "wt", encoding="ascii") as out:
        out.write("n\t" + "\t".join(f"U{j}" for j in range(J + 1)) + "\n")
        for n in range(N + 1):
            out.write("\t".join(map(str, [n] + [U[j][n] for j in range(J + 1)])) + "\n")
    print("exact cumulative table:", raw.name)
```
