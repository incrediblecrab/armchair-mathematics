```python
from collections import Counter
from math import gcd, prod
from sympy import primerange

R = 1024
primes = [int(p) for p in primerange(2049, 50001) if p % 4 == 3]
M = prod(primes)

def seed_terms(a):
    # E[n] = 2**n * Q_n(a), by the Legendre three-term recurrence.
    E = [1, 2]
    for n in range(2, R + 1):
        b = a if n % 2 == 0 else 1
        num = 2 * (2*n - 1) * b * E[-1] - 4 * (n - 1) * E[-2]
        q, rem = divmod(num, n)
        assert rem == 0
        E.append(q)
    return E

def balanced_product(xs):
    if len(xs) <= 16:
        return prod(xs)
    mid = len(xs) // 2
    return balanced_product(xs[:mid]) * balanced_product(xs[mid:])

E1, E4 = seed_terms(-1), seed_terms(-4)
assert E1[7] == -92 * 2**7 and E4[3] == -92
N1, N4 = (balanced_product(E[2:]) for E in (E1, E4))
G1, G4 = gcd(M, N1), gcd(M, N4)
G = gcd(G1, G4)
retained = [p for p in primes if G % p == 0]
assert prod(retained) == G
print("eligible, seed -1, seed -4, both:", len(primes),
      sum(G1 % p == 0 for p in primes), sum(G4 % p == 0 for p in primes),
      len(retained))
print("retained:", retained)

def evaluate(c, p, m, inv):
    Q = [1, 1]
    for n in range(2, m + 1):
        b = c if n % 2 == 0 else 1
        v = (((2*n - 1)*b*Q[-1] - (n - 1)*Q[-2]) * inv[n]) % p
        if not v:
            return n, None
        Q.append(v)
    return None, Q

def certify_survivor(Q, c, p):
    # Independently check H(z)^2 (1 - 2cz + cz^2) = 1 mod (p,z^len(Q)),
    # where H[n] = c^ceil(n/2) Q_n(c). Squaring uses carry-free integer packing.
    width = ((len(Q) * (p - 1)**2).bit_length() + 7) // 8
    scale = W = 1
    digits = bytearray()
    for n, v in enumerate(Q):
        if n % 2:
            scale = scale * c % p
        digits.extend((scale * v % p).to_bytes(width, "little"))
        W = W * v % p
    h = int.from_bytes(digits, "little")
    sq = (h*h).to_bytes(2 * len(digits), "little")
    t1 = t2 = 0
    for n in range(len(Q)):
        t = int.from_bytes(sq[n*width:(n+1)*width], "little")
        assert (t - 2*c*t1 + c*t2) % p == int(n == 0)
        t2, t1 = t1, t
    assert W != 0
    return W

hist = Counter()
covers = []
print("p | first zero ranks for successive k before survivor | survivor k, c, product(Q_r) mod p")
for p in retained:
    m = (p - 1) // 2
    inv = [0, 1]
    for n in range(2, m + 1):
        inv.append(-(p // n) * inv[p % n] % p)
    seed_ranks = [next(n for n in range(2, R + 1) if E[n] % p == 0)
                  for E in (E1, E4)]
    hits = []
    for k in range(1, m + 1):
        c = -k*k % p
        r, Q = evaluate(c, p, m, inv)
        if k <= 2:
            assert r == seed_ranks[k-1]
        if r is not None:
            hits.append(r)
            continue
        assert pow(c, m, p) == p - 1 and len(Q) == m + 1
        W = certify_survivor(Q, c, p)
        hist[k] += 1
        print(p, hits, (k, c, W))
        break
    else:
        covers.append(p)
        print("COUNTEREXAMPLE:", p, "rank by k=1,...,(p-1)/2:", hits)
assert sum(hist.values()) + len(covers) == len(retained)
print("first-survivor k histogram:", sorted(hist.items()))
print("counterexamples:", covers)
```
