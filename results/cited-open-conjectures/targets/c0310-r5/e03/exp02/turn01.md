```python
from math import factorial, prod, log
from fractions import Fraction
from functools import lru_cache
from time import monotonic
import numpy as np
from sympy import isprime

# Reconstruct ordinary coefficients by an inverse NTT and signed integer CRT.
# Only this column family is tested.
primes = []
def prime_at(i):
    while len(primes) <= i:
        p = primes[-1] - 16384 if primes else (1 << 30) - 16384 + 1
        while not isprime(p):
            p -= 16384
        primes.append(p)
    return primes[i]

@lru_cache(None)
def bitrev(L):
    a = [0]
    while len(a) < L:
        a = [2*x for x in a] + [2*x+1 for x in a]
    return np.array(a)

def residues(N, J, D, L, p):
    g = 2
    while True:
        w = pow(g, (p-1)//L, p)
        if pow(w, L//2, p) != 1:
            break
        g += 1
    powers = [1]
    for _ in range(1, L):
        powers.append(powers[-1]*w % p)
    powers = np.array(powers, dtype=np.int64)
    x = powers[:L//2+1]
    nmax = N-1 + J[-1]
    deg = np.arange(nmax+1)[:, None]
    m = np.ones((nmax+1, len(x)), dtype=np.int64)
    for h in range(1, nmax+1):
        m[h:] = m[h:] * ((h + (deg[h:]+1-h)*x) % p) % p

    A = m[np.arange(N)[:, None] + np.array(J)]
    det = np.ones_like(x)
    for i in range(N-1):
        for e in np.flatnonzero(A[i, i] == 0):
            candidates = np.flatnonzero(A[i+1:, i, e])
            if len(candidates):
                j = i+1+candidates[0]
                A[[i, j], i:, e] = A[[j, i], i:, e]
                det[e] = -det[e]
            else:
                det[e] = 0
                A[i, i, e] = 1
        pivot = A[i, i]
        det = det * pivot % p
        inv = np.fromiter((pow(int(z), -1, p) for z in pivot), np.int64, len(x))
        mult = A[i+1:, i] * inv % p
        sub = A[i+1:, i+1:]
        sub[:] = (sub - mult[:, None, :] * A[i, i+1:]) % p
    values = np.empty(L, dtype=np.int64)
    values[:len(x)] = det * A[-1, -1] % p
    j = np.arange(1, L//2)
    values[L-j] = values[j] * powers[(-D*j) % L] % p
    v = values[bitrev(L)].copy()
    h = 1
    while h < L:
        blocks = v.reshape(-1, 2*h)
        left = blocks[:, :h].copy()
        right = blocks[:, h:] * powers[(-np.arange(h)*(L//(2*h))) % L] % p
        blocks[:, :h] = (left + right) % p
        blocks[:, h:] = (left - right) % p
        h *= 2
    v = v * pow(L, -1, p) % p
    assert not v[D+1:].any() and np.array_equal(v[:D+1], v[D::-1])
    return v[:D//2+1]

def bareiss(A):
    prev = 1
    for i in range(len(A)-1):
        pivot = A[i][i]
        assert pivot != 0
        for row in A[i+1:]:
            b = row[i]
            for j in range(i+1, len(A)):
                row[j] = (pivot*row[j] - b*A[i][j]) // prev
        prev = pivot
    return A[-1][-1]

def run(N):
    J = [j+j*j//N for j in range(N)]
    D = N*(N-1)//2 + sum(J)
    d = D+N
    L = 1 << D.bit_length()
    assert L <= 16384
    # In each Leibniz term the sum of degrees is D, and m_n(1)=(n+1)^n.
    bound = factorial(N) * (N+J[-1])**D
    c = [0]*(D//2+1)
    mod = 1
    i = 0
    while mod <= 2*bound:
        p = prime_at(i)
        u = residues(N, J, D, L, p)
        inv = pow(mod, -1, p)
        c = [a + mod*((int(b)-a)*inv % p) for a,b in zip(c,u)]
        mod *= p
        i += 1
    c = [a-mod if 2*a > mod else a for a in c]
    c = [c[min(k,D-k)] for k in range(D+1)]
    assert c[0] == prod(factorial(s) for s in J)*prod(
        y-x for j,y in enumerate(J) for x in J[:j])
    # Independent integer determinant at t=2; not used in reconstruction.
    m2 = [prod(h+2*(n+1-h) for h in range(1,n+1)) for n in range(N+J[-1])]
    assert sum(a << k for k,a in enumerate(c)) == bareiss(
        [[m2[i+j] for j in J] for i in range(N)])
    Q = Fraction(sum(x*x for x in J)+(2*N+1)*sum(J)+N*(N+1)*(2*N+1)//3, d*(d+1))
    shifted = sum((x+1)*(x+2)*prod(Fraction(x+2-y,x-y) for y in J if y!=x) for x in J)
    assert Q == shifted/(d*(d+1))
    bad = [(k,a) for k,a in enumerate(c[:D//2+1]) if a < 0]
    if bad:
        print("COUNTEREXAMPLE:", N, J, D, bad[0], flush=True)
        return False, D+1
    norm = [round(float(Fraction(c[k], c[0]*d**k))/log(d)**k, 8)
            for k in (1,2,4) if k <= D]
    print("N,D =", N,D, "positive =", sum(a>0 for a in c), "of", D+1,
          "strict rises to midpoint =", sum(c[k]>c[k-1] for k in range(1,D//2+1)),
          "N*EQ =", N*Q, "normalized k=1,2,4 =", norm, flush=True)
    if N in (3,5,8):
        print("exact (k,c_k):", [(k,c[k]) for k in sorted({N,D//3})], flush=True)
    return True, D+1

start = monotonic()
total = 0
for N in [*range(2,19),20,22,24]:
    if monotonic()-start > 150:
        break
    ok, count = run(N)
    total += count
    if not ok:
        break
print("ordinary coefficients checked:", total, "elapsed seconds:", round(monotonic()-start,1))
```
