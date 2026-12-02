```python
from itertools import count
from math import factorial, prod
from hashlib import sha256
import numpy as np
from sympy import Matrix, isprime

def entry(n):
    c = [1]
    for h in range(1, n + 1):
        c = [h*x + (n+1-h)*y for x, y in zip(c + [0], [0] + c)]
    return c

def ntt(a, rev, w, p):
    L = len(rev)
    a = a[:, rev].copy()
    powers = [1]
    for _ in range(1, L//2):
        powers.append(powers[-1]*w % p)
    powers = np.array(powers, dtype=np.int64)
    h = 1
    while h < L:
        blocks = a.reshape(a.shape[0], -1, 2*h)
        u = blocks[:, :, :h].copy()
        v = blocks[:, :, h:] * powers[::L//(2*h)] % p
        blocks[:, :, :h] = (u + v) % p
        blocks[:, :, h:] = (u - v) % p
        h *= 2
    return a

def grid_determinants(a, p):
    r, _, L = a.shape
    d = np.ones(L, dtype=np.int64)
    for i in range(r):
        for j in range(i+1, r):
            swap = (a[i, i] == 0) & (a[j, i] != 0)
            if swap.any():
                a[i][:, swap], a[j][:, swap] = a[j][:, swap], a[i][:, swap]
                d[swap] *= -1
        pivot = a[i, i]
        d = d * pivot % p
        if i+1 < r:
            inv = np.fromiter((pow(int(x), -1, p) if x else 0 for x in pivot),
                              dtype=np.int64, count=L)
            f = a[i+1:, i, :] * inv % p
            a[i+1:, i+1:, :] = (a[i+1:, i+1:, :] -
                                  f[:, None, :] * a[i, i+1:, :]) % p
    return d

def run(r, s):
    D, N = r*(s+r-1), s+2*r-2
    bits = D.bit_length()
    L = 1 << bits
    rev = np.array([int(f"{i:0{bits}b}"[::-1], 2) for i in range(L)])
    idx = np.add.outer(np.arange(r), np.arange(r))
    polys = [entry(n) for n in range(s, N+1)]
    B = factorial(r)*(N+1)**D
    c, M, primes = [0]*(D+1), 1, 0
    p = ((2**31-2)//L)*L + 1
    while M <= 2*B:
        while not isprime(p):
            p -= L
        for g in count(2):
            w = pow(g, (p-1)//L, p)
            if pow(w, L//2, p) == p-1:
                break
        a = np.zeros((len(polys), L), dtype=np.int64)
        for i, row in enumerate(polys):
            a[i, :len(row)] = [x % p for x in row]
        vals = grid_determinants(ntt(a, rev, w, p)[idx], p)
        residues = ntt(vals[None, :], rev, pow(w, -1, p), p)[0] * pow(L, -1, p) % p
        assert not residues[D+1:].any()
        inv = pow(M, -1, p)
        c = [x + M*(((int(y)-x)*inv) % p) for x, y in zip(c, residues[:D+1])]
        M *= p
        primes += 1
        p -= L
    c = [x-M if 2*x > M else x for x in c]
    assert max(map(abs, c)) <= B
    assert c == c[::-1]
    assert c[0] == prod(factorial(j)*factorial(s+j) for j in range(r))

    for t in (1, 2):
        v = [prod(h+(n+1-h)*t for h in range(1, n+1)) for n in range(s, N+1)]
        exact = int(Matrix(r, r, lambda i, j: v[i+j]).det(method="bareiss"))
        assert sum(x*t**k for k, x in enumerate(c)) == exact
        if t == 1 and exact > 0:
            dp = [1] + [0]*((1 << r)-1)
            for mask in range(1, 1 << r):
                i = mask.bit_count()-1
                dp[mask] = sum(dp[mask ^ (1 << j)] * v[i+j]
                               for j in range(r) if mask & (1 << j))
            print("floor(log2(permanent(1)/determinant(1)))", (dp[-1]//exact).bit_length()-1)

    m = D//2
    negatives = [(k, x) for k, x in enumerate(c) if x < 0]
    print("r,s,D,N,L,primes,CRT_bits:", r, s, D, N, L, primes, M.bit_length())
    print("positive,zero,negative:", sum(x > 0 for x in c), c.count(0), len(negatives))
    print("bulk k=6..midpoint positive/total:", sum(x > 0 for x in c[6:m+1]), m-5)
    print("strict increases to midpoint:", sum(c[k] > c[k-1] for k in range(1, m+1)), "/", m)
    print("midpoint residue mod 10^12:", f"{c[m] % 10**12:012d}")
    print("SHA256(comma-separated decimal c_0,...,c_D):",
          sha256(",".join(map(str, c)).encode("ascii")).hexdigest())
    if (r, s) == (6, 32):
        print("exact c_111:", c[m])
    if negatives:
        print("COUNTEREXAMPLE I,J,k,c_k:", tuple(range(r)), tuple(range(s, s+r)), *negatives[0])
    print(flush=True)

for case in ((6, 32), (10, 32), (6, 128)):
    run(*case)
```
