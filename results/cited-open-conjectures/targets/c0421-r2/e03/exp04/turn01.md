```python
import time
from fractions import Fraction
import numpy as np
from sympy import primerange, primitive_root

def scan(p):
    k = (p - 1) // 24
    m, n = 3*k, 12*k
    g = int(primitive_root(p))
    exps = (1, 3, 5, 7)
    omega = tuple(pow(g, e*m, p) for e in exps)
    assert len(set(omega)) == 4 and all(pow(w, 4, p) == p-1 for w in omega)

    # Each row of C lists the simple roots of Y^m - omega[i].
    h = [1]
    step = pow(g, 8, p)
    for _ in range(1, m):
        h.append(h[-1]*step % p)
    C = np.outer([pow(g, e, p) for e in exps], np.array(h, dtype=np.int64)) % p
    assert np.unique(C).size == n and h[-1]*step % p == 1
    assert p**3 + p**2 < 2**63

    inv = [0, 1]
    for j in range(2, n+1):
        inv.append(-(p//j)*inv[p % j] % p)

    def evaluate(product=False):
        a, b = np.ones_like(C), np.ones_like(C)  # Q_0, Q_1
        acc = np.ones_like(C) if product else np.zeros_like(C)
        for r in range(1, n):
            t = ((2*r+1)*inv[r+1] % p)*b
            if r & 1:
                t *= C
            a, b = b, (t + (-r*inv[r+1] % p)*a) % p
            if product:
                acc = acc*b % p
            else:
                acc += (b == 0)
        return acc

    hits = evaluate()
    S = tuple(map(int, hits.sum(axis=1)))
    D = tuple(map(int, np.count_nonzero(hits, axis=1)))
    U = n - sum(D)
    if min(S) >= m:
        prod = evaluate(product=True)  # CRT representation of the four row products
        assert np.array_equal(prod == 0, hits != 0)
        print("THRESHOLD p,m,omega,S,D,repeats,surplus,U:", p, m, omega, S, D,
              tuple(s-d for s,d in zip(S,D)), tuple(s-m for s in S), U, flush=True)
    if U == 0:
        print("APPARENT ZERO: independently verify coefficient remainder at", p, flush=True)
        return (p, m, omega, S, D, U, None)

    c = int(C[hits == 0].min())
    assert pow(c, n, p) == p-1
    # Separate scalar check: h_r = r! Q_r(c). Remove all factorials at the end.
    a = b = fact = factorial_product = h_product = 1
    for r in range(1, n):
        a, b = b, ((2*r+1)*(c if r & 1 else 1)*b - r*r*a) % p
        fact = fact*(r+1) % p
        factorial_product = factorial_product*fact % p
        h_product = h_product*b % p
    q_product = h_product*pow(factorial_product, -1, p) % p
    assert q_product != 0
    return (p, m, omega, S, D, U, (c, q_product))

def summarize(rows):
    if not rows:
        return
    print("Record format: (p, 3k, omega, S, D, U, (survivor, Q-product))")
    print("range/count:", rows[0][0], rows[-1][0], len(rows))
    print("primes with total S>=12k / all four S>=3k / individual blocks S>=3k:",
          sum(sum(x[3]) >= 4*x[1] for x in rows),
          sum(min(x[3]) >= x[1] for x in rows),
          sum(s >= x[1] for x in rows for s in x[3]))
    print("aggregate n,S,D,U:", sum(4*x[1] for x in rows), sum(sum(x[3]) for x in rows),
          sum(sum(x[4]) for x in rows), sum(x[5] for x in rows))
    for label, fn in [
        ("highest min(S)/3k", lambda x: Fraction(min(x[3]), x[1])),
        ("highest single S/3k", lambda x: Fraction(max(x[3]), x[1])),
        ("highest total S/12k", lambda x: Fraction(sum(x[3]), 4*x[1])),
        ("highest covered fraction", lambda x: Fraction(sum(x[4]), 4*x[1])),
    ]:
        x = max(rows, key=fn)
        print(label, fn(x), x)
    print(flush=True)

start = time.monotonic()
bands = [
    [int(p) for p in primerange(50001, 53000) if p % 24 == 1][:10],
    [int(p) for p in primerange(5001, 12001) if p % 24 == 1],
]
for primes in bands:
    rows = []
    for p in primes:
        if time.monotonic() - start > 240:
            break
        row = scan(p)
        rows.append(row)
        if len(rows) == 1:
            print("first:", row, flush=True)
        if row[5] == 0:
            break
    summarize(rows)
    if rows and rows[-1][5] == 0:
        break
```
