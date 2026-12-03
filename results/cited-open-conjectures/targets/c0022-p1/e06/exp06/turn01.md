```python
from math import prod
from fractions import Fraction
import numpy as np

N = 2**18 - 1
def mul(x, y, f):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & (1 << 18):
            x ^= f
    return z

def xpow(e, f):
    z, x = 1, 2
    while e:
        if e & 1:
            z = mul(z, x, f)
        x = mul(x, x, f)
        e >>= 1
    return z

f = next(f for f in range(2**18 + 1, 2**19, 2)
         if xpow(N, f) == 1 and
         all(xpow(N // p, f) != 1 for p in (3, 7, 19, 73)))
E = np.empty(N, dtype=np.int64)
x = 1
for j in range(N):
    E[j] = x
    x <<= 1
    if x & (1 << 18):
        x ^= f
assert x == 1 and len(np.unique(E)) == N
print("Primitive modulus (bitmask):", hex(f))

# M_t^* L M_t sends (a,b) to (t^513 a,t^516 b).
# On F*, the b-orbits are the three cube classes; K*=<g^513>
# lies in the class of 1. In each case a still ranges over all K.
K = np.r_[0, E[::513]]
j = np.arange(N // 3, dtype=np.int64)  # x=g^j modulo GF(4)*
rows = []
for s in range(3):
    # T_b^*(x)=b^128 x^65536. For b=g^s and x!=0, L(x)=0
    # determines a uniquely. Count kernel lines, not kernel vectors.
    a = E[(s + 3*j) % N] ^ E[(128*s + 65535*j) % N]
    lines = np.bincount(a, minlength=N+1)[K]
    assert set(lines.tolist()) <= {0, 1, 5}
    row = tuple(int(np.count_nonzero(lines == t)) for t in (5, 1, 0))
    assert sum(row) == 512
    rows.append(row)
    print(f"b=g^{s}: counts for ranks (7,8,9) =", row)

def U(r):
    return 2**(r*(r-1)//2) * prod(2**i - (-1)**i for i in range(1, r+1))

K3, rem = divmod(prod(4**9 - 4**j for j in range(3)), U(3))
D, rem2 = divmod(U(7), U(3)*U(4))
assert rem == rem2 == 0
print("Ambient rank-three count K3 =", K3, "; decompositions per rank-seven word =", D)

for name, weights in [("GF(512)", (511, 0, 0)), ("F", (N//3,)*3)]:
    A7, A8, A9 = (sum(w * row[i] for w, row in zip(weights, rows))
                  + (511 if i == 2 else 0) for i in range(3))
    assert 1 + A7 + A8 + A9 == 512*(1 + sum(weights))
    mean = Fraction(A7 * D, K3)
    print(f"B={name}: (A7,A8,A9)={(A7,A8,A9)}; mean={mean}; integral={mean.denominator == 1}")
```
