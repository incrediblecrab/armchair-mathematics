```python
from math import isqrt, prod
import numpy as np
from sympy import isprime, primerange

def modulus(t):
    m = prod(primerange(3, 2*t))
    return m * ((6 * pow(m, -1, 8)) % 8) - 1, 8*m

def family(t, bound):
    a, step = modulus(t)
    return [p for p in range(a, bound + 1, step) if isprime(p)]

def witness_product(p, c):
    n = (p - 1)//2
    assert pow(c, n, p) == p-1
    # u,v are (j-1)! Q_{j-1}(c), j! Q_j(c).
    u = v = numerator = factorial = denominator = 1
    for j in range(1, n):
        u, v = v, ((2*j+1)*(c if j & 1 else 1)*v - j*j*u) % p
        if not v:
            return 0
        numerator = numerator*v % p
        factorial = factorial*(j+1) % p
        denominator = denominator*factorial % p
    return numerator*pow(denominator, -1, p) % p

def full_count(p):
    n = (p-1)//2
    square = np.zeros(p, dtype=bool)
    square[np.arange(n+1, dtype=np.int64)**2 % p] = True
    c = np.flatnonzero(~square).astype(np.int64)
    assert c.size == n and p**3 + p**2 < 2**63
    t = (next(q for q in primerange(3, p+1) if (p+1) % q)-1)//2
    R = 1 + isqrt(4*n-1)
    first = np.zeros(n, dtype=np.int64)
    u = np.ones_like(c)
    v = u.copy()
    snapshots = {}
    M = hits = 0
    for r in range(2, n+1):
        inv = pow(r, -1, p)
        a, b = (2*r-1)*inv % p, (1-r)*inv % p
        u, v = v, ((a*c if not r & 1 else a)*v + b*u) % p
        zero = v == 0
        first[zero & (first == 0)] = r
        hits += int(np.count_nonzero(zero))
        M += int(bool(square[2*r-1]) != bool(r & 1))
        if r in (t, R, n):
            S = int(np.count_nonzero(first == 0))
            snapshots[r] = (M, hits, n-S, S)
            assert r*r//4-hits >= (M+1)//2
    assert snapshots[t][0] == 0
    survivors = c[first == 0]
    if not survivors.size:
        print("COUNTEREXAMPLE:", p, list(zip(c.tolist(), first.tolist())), flush=True)
        raise SystemExit
    w = int(survivors[0])
    product = witness_product(p, w)
    assert product
    return t, snapshots[t][2], R, snapshots[R], n, snapshots[n], w, product

print("Full enumeration: all t>=5 family primes up to 50000.")
print("p, t, distinct prefix hits, R, (M,hits,distinct,S)_R, n, (M,hits,distinct,S)_n, least c, product")
for p in family(5, 50000):
    print(p, *full_count(p), flush=True)

# Full-range witnesses for stronger congruences, including the prime with
# the most prefix hits among the first eight tested at t=8 and the tied
# best (least prime) at t=9. No survivor counts are inferred from one point.
for t, p in [(8, 750749), (9, 4594589), (9, 8678669), (11, 29099069)]:
    a, step = modulus(t)
    assert isprime(p) and (p-a) % step == 0
    n = (p-1)//2
    for c in range(2, p):
        if pow(c, n, p) != p-1:
            continue
        product = witness_product(p, c)
        if product:
            print("Full witness (t,p,n,c,c^n,product Q_0..Q_n):",
                  t, p, n, c, pow(c, n, p), product, flush=True)
            break
    else:
        print("Every nonresidue has zero product: p =", p, flush=True)
        break
```
