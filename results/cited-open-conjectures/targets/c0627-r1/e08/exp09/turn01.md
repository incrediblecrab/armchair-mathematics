```python
from itertools import product
from math import comb, prod
from random import Random

import numpy as np
from sympy import isprime

A = [(0,0,0), (0,1,1), (1,0,1), (1,1,0), (1,1,1)]
M = [[3,3,3,3,15], [15,3,15,3,0], [11,15,11,15,11],
     [0,0,0,0,0], [0,15,15,15,15]]
caps = {0: (), 3: (3,), 11: (3,3,3,2), 15: (3,3,3,3,3)}
assert sum(map(sum, M)) == 186

# A uniform certificate: reserve the two cap-15 cells in row 1 for carry repair.
X = [[0]*5, [8,0,8,0,0], [8,12,8,12,8], [0]*5, [0,8,8,8,8]]
assert sum(map(sum, X)) == 96
assert all(sum(row) % 16 == 0 for row in X)
assert all(0 <= n <= m and n % 4 == 0
           for xr,mr in zip(X,M) for n,m in zip(xr,mr))

H = [0]*64
for v in product(range(4), repeat=5):
    if sum(v) == 8:
        s = [sum(t*b[d] for t,b in zip(v,A)) % 4 for d in range(3)]
        H[16*s[0] + 4*s[1] + s[2]] += prod(comb(3,t) for t in v)
assert sum(H) == comb(15,8)
h = sorted(H)
# Invertible matrices and the required complementary sum only permute H.
pair_floor = sum(a*b for a,b in zip(h,reversed(h)))
others = prod(comb(M[i][j], X[i][j]) for i,j in product(range(5), repeat=2)
              if (i,j) not in ((1,0),(1,2)))
print("8-selection carry support, min, max:", sum(bool(t) for t in H), min(H), max(H))
print("pair floor, other indexed choices, universal N96 lower bound:",
      pair_floor, others, pair_floor*others, flush=True)

I = ((1,0,0),(0,1,0),(0,0,1))
def det(U):
    (a,b,c),(d,e,f),(g,h,i) = U
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

def row_tables(seed):
    rng = Random(seed)
    tables = []
    for i, mr in enumerate(M):
        L = sum(mr)
        if not L:
            continue
        # Even the largest row has only 63 terms; each layer fits signed int64.
        D = np.zeros((L+1,16,16,16), dtype=np.int64)
        D[0,0,0,0] = 1
        used = 0
        for j,m in enumerate(mr):
            if not m:
                continue
            U, w = I, (0,0,0)
            if seed is not None:
                w = tuple(rng.randrange(4) for _ in range(3))
                while True:
                    U = tuple(tuple(rng.randrange(4) for _ in range(3)) for _ in range(3))
                    if det(U) % 2:
                        break
            for b,c in zip(A,caps[m]):
                g = tuple((A[j][d]+4*(w[d]+sum(a*x for a,x in zip(U[d],b)))) % 16
                          for d in range(3))
                # One factor (1+zX^g) per indexed copy gives binomial weights.
                for _ in range(c):
                    D[1:used+2] += np.roll(D[:used+1], g, axis=(1,2,3))
                    used += 1
        assert used == L
        F = D[::16].copy()
        assert all(int(layer.sum()) == comb(L,16*n) for n,layer in enumerate(F))
        tables.append(F)
    return tables

# Exact cyclic convolutions via finite-field Fourier transforms and CRT.
bound = comb(186,96)
fields = []
P, p = 1, 2**29+1
while P <= bound:
    if isprime(p):
        a = 2
        while pow(pow(a,(p-1)//16,p),8,p) != p-1:
            a += 1
        z = pow(a,(p-1)//16,p)
        K = np.array([[pow(z,u*v,p) for v in range(16)] for u in range(16)],
                     dtype=np.int64)
        assert 16*(p-1)**2 < 2**63
        fields.append((p,K))
        P *= p
    p -= 16

def full_count(tables):
    profiles = [v for v in product(*(range(len(f)) for f in tables)) if sum(v)==6]
    N, modulus = 0, 1
    for p,K in fields:
        spectrum = []
        for f in tables:
            a = f % p
            for axis in (1,2,3):
                a = np.moveaxis((np.moveaxis(a,axis,-1) @ K) % p,-1,axis)
            spectrum.append(a)
        total = 0
        for v in profiles:
            a = spectrum[0][v[0]]
            for f,n in zip(spectrum[1:],v[1:]):
                a = (a*f[n]) % p
            total += int(a.sum())
        residue = total*pow(4096,-1,p) % p
        N += modulus*((residue-N)*pow(modulus,-1,p) % p)
        modulus *= p
    assert pair_floor*others <= N <= bound < modulus
    return N

for seed in (None, 0, 1, 2, 3, 4, 5, 6, 7):
    print("identity" if seed is None else f"seed {seed}", "full indexed N96:",
          full_count(row_tables(seed)), flush=True)
```
