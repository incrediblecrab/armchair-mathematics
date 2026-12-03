```python
from math import factorial, comb
from fractions import Fraction
from collections import Counter, defaultdict
from sympy import nextprime
import numpy as np

N, H = 181, 31
L = 2*N + 1
facts = [factorial(n) for n in range(N+1)]
U = [[0]*(N+1) for _ in range(H+1)]
U[0][0] = 1
M, p, primes = 1, 2**26, []

while M <= facts[N]:
    p = int(nextprime(p))
    primes.append(p)
    assert L*(p-1)**2 < 2**63
    invfac = np.array([pow(factorial(i), -1, p) for i in range(N+H+1)],
                      dtype=np.int64)
    fac = np.array([f % p for f in facts], dtype=np.int64)
    scale = fac*fac % p
    invM = pow(M, -1, p)

    def mul(a, b, limit=L):
        return np.convolve(a, b)[:limit] % p

    def inverse(a):
        v = np.array([pow(int(a[0]), -1, p)], dtype=np.int64)
        while len(v) < L:
            m = min(L, 2*len(v))
            e = -mul(a[:m], v, m)
            e[0] += 2
            v = mul(v, e % p, m)
        return v

    def lift(h, det):
        assert not det[1::2].any()
        residues = det[::2]*scale % p
        for n, r in enumerate(residues):
            old = U[h][n]
            U[h][n] = old + M*((int(r)-old)*invM % p)

    # Symmetric Toeplitz Levinson recursion for all leading minors of (2.4).
    r = []
    for s in range(H):
        v = np.zeros(L, dtype=np.int64)
        z = len(v[s::2])
        v[s::2] = invfac[:z]*invfac[s:s+z] % p
        r.append(v)
    pivot = r[0]
    det = pivot
    lift(1, det)
    a = []
    for j in range(1, H):
        b = r[j].copy()
        for i, ai in enumerate(a, 1):
            b += mul(ai, r[j-i])
        q = -mul(b % p, inverse(pivot)) % p
        a = [(ai + mul(q, aj)) % p for ai, aj in zip(a, reversed(a))] + [q]
        e = -mul(q, q)
        e[0] += 1
        pivot = mul(pivot, e % p)
        det = mul(det, pivot)
        lift(j+1, det)
    M *= p

P = [[0] + [U[h][n]-U[h-1][n] for h in range(1,H+1)] for n in range(N+1)]
for n in range(1, N+1):
    assert min(P[n]) >= 0 and sum(P[n]) <= facts[n]
    assert P[n][1] == 1 and P[n][2] == comb(2*n,n)//(n+1)-1
    if n <= H:
        assert sum(P[n]) == facts[n] and P[n][n] == 1

# Independent Robinson-Schensted / Young branching check through row 32.
shapes = {(): 1}
for n in range(1, 33):
    nxt = defaultdict(int)
    for lam, f in shapes.items():
        for i in range(len(lam)):
            if i == 0 or lam[i] < lam[i-1]:
                nxt[lam[:i] + (lam[i]+1,) + lam[i+1:]] += f
        nxt[lam + (1,)] += f
    shapes = nxt
    row = [0]*(n+1)
    for lam, f in shapes.items():
        row[lam[0]] += f*f
    assert row[1:H+1] == P[n][1:min(n,H)+1]

def splits(k,n):
    return [P[k][i]*P[n+1][2*k-i] - P[k+1][i]*P[n][2*k-i]
            for i in range(1,k+2)]

records = {}
for k in range(2,17):
    for n in range(max(18,2*k),181):
        s = splits(k,n)
        center = s[k-1]
        assert center == P[n+1][k] - k*k*P[n][k]
        records[k,n] = (center, sum(s)-center, sum(s))

def sign(x):
    return (x > 0) - (x < 0)

print("CRT:", len(primes), "primes, first/last:", primes[0], primes[-1],
      "modulus bits:", M.bit_length(), "181! bits:", facts[N].bit_length())
print("number of cases:", len(records))
print("sign triples (center, rest, total):",
      dict(Counter(tuple(map(sign, v)) for v in records.values())))
print("k, cases, negative centers, positive rests, positive totals, total strictly increasing with n")
for k in range(2,17):
    group = [v for (kk,n),v in records.items() if kk == k]
    print(k, len(group), sum(c<0 for c,r,t in group), sum(r>0 for c,r,t in group),
          sum(t>0 for c,r,t in group), all(a[2]<b[2] for a,b in zip(group,group[1:])))

smallest = min(records, key=lambda kn: records[kn][2])
print("minimum total: (k,n), (center, rest, total):", smallest, records[smallest])
compensated = [kn for kn,(c,r,t) in records.items() if c<0 and r>0]
if compensated:
    closest = max(compensated, key=lambda kn: Fraction(-records[kn][0], records[kn][1]))
    c,r,t = records[closest]
    print("largest canceled fraction: (k,n), (center, rest, total), -center/rest:",
          closest, (c,r,t), Fraction(-c,r))
print("larger-k example: (16,32), (center, rest, total):", records[16,32])
bad = [kn for kn,v in records.items() if v[2]<0]
if bad:
    k,n = min(bad)
    print("witness (m,n,d):", (k+1,n,2*k), "signed splits in i=1,...,k+1 order:",
          splits(k,n), "sum:", records[k,n][2])
```
