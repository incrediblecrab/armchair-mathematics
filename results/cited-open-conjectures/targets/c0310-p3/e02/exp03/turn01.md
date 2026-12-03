```python
from functools import lru_cache
from itertools import count
from math import factorial, prod
from hashlib import sha256
from sympy import Matrix, isprime

L = 32
cases = []
for m in (4, 6, 8):
    I = tuple(range(2*m))
    for g in (0, 3, 8):
        J = tuple(range(0, 2*m, 2)) + tuple(2*m + 2*g + 2*j + 1 for j in range(m))
        S, N = sum(I) + sum(J), I[-1] + J[-1]
        for u in (1, 4):
            bound = factorial(len(I)) * (u*(N+1))**S
            cases.append((m, g, u, I, J, S, N, bound))

Nmax = max(c[6] for c in cases)
max_bound = max(c[7] for c in cases)
primes, M = [], 1
for p in count(2**30 + 1, L):
    if not isprime(p):
        continue
    for a in count(2):
        w = pow(a, (p-1)//L, p)
        if pow(w, L//2, p) == p-1:
            break
    roots = tuple(pow(w, j, p) for j in range(L))
    invL = pow(L, -1, p)
    inverse = tuple(tuple(invL * roots[(-j*k) % L] % p for j in range(L))
                    for k in range(L))
    primes.append((p, roots, inverse))
    M *= p
    if M > 2*max_bound:
        break

def moments(u, t, N):
    return [prod(h*u + (n+1-h)*t for h in range(1, n+1)) for n in range(N+1)]

@lru_cache(None)
def tables(q, u):
    p, roots, _ = primes[q]
    return [[x % p for x in moments(u, t, Nmax)] for t in roots]

def det_mod(f, I, J, p):
    A = [[f[i+j] for j in J] for i in I]
    r, d = len(I), 1
    for k in range(r):
        s = next((i for i in range(k, r) if A[i][k]), None)
        if s is None:
            return 0
        if s != k:
            A[k], A[s] = A[s], A[k]
            d = -d
        v = A[k][k]
        d = d*v % p
        inv, tail = pow(v, -1, p), A[k][k+1:]
        for row in A[k+1:]:
            if row[k]:
                b = row[k]*inv % p
                row[k+1:] = [(x-b*y) % p for x, y in zip(row[k+1:], tail)]
    return d

def direct(u, t, I, J, N):
    f = moments(u, t, N)
    return int(Matrix([[f[i+j] for j in J] for i in I]).det(method="domain-ge"))

digest = sha256()
least = None
negative = []
counts = [0, 0, 0]
print("m g u S primes positive zero negative argmin floor(10^6*min/mean) sign_D(u,-1)")
for m, g, u, I, J, S, N, bound in cases:
    M, R = 1, [0]*L
    for q, (p, _, inverse) in enumerate(primes):
        values = [det_mod(f, I, J, p) for f in tables(q, u)]
        residues = [sum(x*y for x, y in zip(row, values)) % p for row in inverse]
        invM = pow(M, -1, p)
        R = [x + M*(((y-x)*invM) % p) for x, y in zip(R, residues)]
        M *= p
        if M > 2*bound:
            break
    assert M > 2*bound
    R = [x if 2*x < M else x-M for x in R]
    assert all(abs(x) <= bound for x in R)
    total = sum(R)
    alternating = sum(R[::2]) - sum(R[1::2])
    assert total == direct(u, 1, I, J, N)
    assert alternating == direct(u, -1, I, J, N)
    if u == 1:
        assert all(R[k] == R[(S-k) % L] for k in range(L))
        assert (-1)**(m*(m-1)//2) * alternating > 0
    signs = [sum(x > 0 for x in R), R.count(0), sum(x < 0 for x in R)]
    counts = [x+y for x, y in zip(counts, signs)]
    lo = min(R)
    argmin = [k for k, x in enumerate(R) if x == lo]
    print(m, g, u, S, q+1, *signs, argmin,
          (10**6*L*lo)//total if total > 0 else None,
          (alternating > 0)-(alternating < 0), flush=True)
    for k, x in enumerate(R):
        digest.update(f"{m},{g},{u},{k},{x}\n".encode("ascii"))
        if x < 0:
            negative.append((m, g, u, k, x))
        item = (x, m, g, u, k)
        if least is None or item < least:
            least = item
    if (m, g, u) == (6, 0, 1):
        print("m=6 g=0 u=1: even total minus odd total =", alternating)
print("overall (+,0,-):", counts)
print("smallest residue sum (value,m,g,u,residue):", least)
print("negative classes:", negative)
print("SHA256 of ordered m,g,u,residue,value lines:", digest.hexdigest())
```
