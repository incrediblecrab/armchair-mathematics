```python
from math import gcd, prod
from sympy import primerange

def gaussian_sieve(M, N, j):
    if M == 1:
        return 1
    a, b, u, v = 1, 0, 1, 0  # L_{r-1}, L_r
    A, B = 1, 0              # product through L_r
    for r in range(1, N):
        k, h = 2*r + 1, r*r
        if r & 1:
            k *= j*j
            s, t = -k*v - h*a, k*u - h*b
        else:
            s, t = k*u - h*a, k*v - h*b
        a, b, u, v = u, v, s % M, t % M
        A, B = (A*u - B*v) % M, (A*v + B*u) % M
    return gcd(M, A, B)

def probes(p, j):
    i = pow(2, (p-1)//4, p)
    assert i*i % p == p-1
    c = j*j*min(i, p-i) % p
    return c, p-c

def first_hit(p, c):
    m = (p-1)//2
    a = b = 1
    for r in range(1, m):
        a, b = b, ((2*r+1)*(c if r & 1 else 1)*b - r*r*a) % p
        if b == 0:
            return r+1
    return None

def q_certificate(p, c):
    m = (p-1)//2
    a = b = product = 1
    first = None
    for r in range(1, m):
        a, b = b, (((2*r+1)*(c if r & 1 else 1)*b - r*a)
                   * pow(r+1, -1, p)) % p
        product = product*b % p
        if b == 0 and first is None:
            first = r+1
    character = pow(c, m, p)
    assert character == p-1 and (first is None) == (product != 0)
    return c, first, product, character

for N in (16384, 32768):
    active = [int(p) for p in primerange(N+1, 2*N) if p % 8 == 5]
    M = prod(active)
    history = [active]
    print("N =", N, "initial primes =", len(active), flush=True)
    for j in range(1, 9):
        M = gaussian_sieve(M, N, j)
        filtered = [p for p in active if M % p == 0]
        direct = [p for p in active
                  if all(first_hit(p, c) is not None for c in probes(p, j))]
        assert filtered == direct and M == prod(filtered)
        active = filtered
        history.append(active)
        print("pairs =", j, "passing =", len(active),
              "primes =" if len(active) <= 12 else "",
              active if len(active) <= 12 else "", flush=True)

    depth = max(j for j, primes in enumerate(history) if primes)
    p = min(history[depth])
    print("deepest prefix =", depth, "example p =", p,
          "m =", (p-1)//2, flush=True)
    for j in range(1, min(depth+1, 8)+1):
        print("j =", j, "(c, first zero row, product of Q, c^m) =",
              [q_certificate(p, c) for c in probes(p, j)], flush=True)
    print("eight-pair finalists:", history[8], flush=True)
```
