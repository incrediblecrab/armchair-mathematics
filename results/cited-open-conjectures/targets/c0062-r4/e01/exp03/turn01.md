```python
from functools import cache
from math import comb
import numpy as np
from sympy import Poly, Symbol, ZZ

t = Symbol("t")
T = Poly(t, t, domain=ZZ)
one = T**0
zero = T - T

@cache
def gaussian(n, j):
    if j < 0 or j > n:
        return zero
    if j == 0 or j == n:
        return one
    return gaussian(n-1, j-1) + T**j * gaussian(n-1, j)

@cache
def tfact(n):
    if n == 0:
        return one
    return tfact(n-1) * gaussian(n, 1)

def binary_statistics(lam):
    shape = tuple(sum(x > c for x in lam) for c in range(lam[0]))
    n = sum(lam)
    N = sum(r*w for r, w in enumerate(shape))
    # French diagram: r=0 is the bottom row; reading order is top down.
    cells = [(r, c) for r in reversed(range(len(shape))) for c in range(shape[r])]
    masks = np.arange(1 << n, dtype=np.int32)
    bit = {x: ((masks >> i) & 1).astype(np.int16) for i, x in enumerate(cells)}
    ones = sum(bit.values())
    inv = np.zeros_like(ones)
    maj = np.zeros_like(ones)
    for i, (r, c) in enumerate(cells):
        high = bit[r, c]
        for s, d in cells[i+1:]:
            if s == r or (s == r-1 and d < c):
                inv += high * (1 - bit[s, d])
        if r:
            descent = high * (1 - bit[r-1, c])
            arm = shape[r] - c - 1
            leg = sum(w > c for w in shape[r+1:])
            inv -= arm * descent
            maj += (leg + 1) * descent
    assert inv.min() >= 0 and maj.max() <= N
    return cells, N, ones, inv, maj

for lam in [(5,4,3,2,1), (6,4,3,2,1), (6,5,4,2,1)]:
    cells, N, ones, inv, maj = binary_statistics(lam)
    n = sum(lam)
    h = n // 2
    for k in (2,4,7):
        degree = inv + k*(N-maj)
        M = []
        for j in range(h+1):
            counts = np.bincount(degree[ones == j])
            assert counts.sum() == comb(n, j)
            assert np.array_equal(counts, np.bincount(degree[ones == n-j]))
            M.append(Poly.from_list(counts[::-1].tolist(), gens=t, domain=ZZ))
        assert M[0] == T**(k*N)
        assert M[1] == sum((T**(c+k*(N-r)) for r,c in cells), zero)

        S = []
        for a in range(h+1):
            S.append(M[a] - sum((gaussian(n-2*b, a-b)*S[b] for b in range(a)), zero))
        def normalized(a):
            return (S[a]*tfact(a)*tfact(n-2*a)).exquo((one-T)**a)
        assert normalized(0) == T**(k*N)*tfact(n)
        for a in (h-1, h):
            # Independent inverse Pieri expression from (7.4)-(7.5).
            alt = sum(((-1)**(a-j) * T**((a-j)*(a-j+1)//2)
                       * gaussian(n-a-j, a-j) * (M[j]-(M[j-1] if j else zero))
                       for j in range(a+1)), zero)
            assert alt == S[a]
            F = normalized(a)
            if F.is_zero:
                print("ZERO", lam, k, a)
                continue
            coeff = list(map(int, reversed(F.all_coeffs())))
            lo = next(d for d,v in enumerate(coeff) if v)
            neg = [(d,v) for d,v in enumerate(coeff) if v < 0]
            print("lambda,k,a", lam,k,a, "support endpoints", (lo,len(coeff)-1),
                  "endpoint coeffs", (coeff[lo],coeff[-1]), "min on interval", min(coeff[lo:]),
                  "internal zeros", coeff[lo:].count(0), "negative count", len(neg),
                  "first negative", neg[:1], "F(1)", sum(coeff), flush=True)
```
