```python
from functools import cache
from math import comb, prod
from tempfile import NamedTemporaryFile
import numpy as np
from sympy import Poly, Symbol, ZZ

t = Symbol("t")
T = Poly(t, t, domain=ZZ)
one, zero = T**0, T*0

@cache
def gaussian(n, a):
    if not 0 <= a <= n:
        return zero
    if a == 0 or a == n:
        return one
    return gaussian(n-1, a-1) + T**a * gaussian(n-1, a)

@cache
def poch(a):
    return prod((one - T**i for i in range(1, a+1)), start=one)

def filling_statistics(lam):
    # French diagram of lam': row 0 is the bottom row.
    rows = [sum(w > c for w in lam) for c in range(lam[0])]
    n = sum(rows)
    masks = np.arange(1 << n, dtype=np.uint32)
    cells = [(r, c) for r, w in enumerate(rows) for c in range(w)]
    bit = {u: ((masks >> i) & 1).astype(np.int16) for i, u in enumerate(cells)}
    twos = sum(bit.values(), np.zeros(len(masks), dtype=np.int16))
    inv, maj = np.zeros_like(twos), np.zeros_like(twos)
    for (r, c), x in bit.items():
        for d in range(c+1, rows[r]):
            inv += x * (1 - bit[r, d])
        if r:
            for d in range(c):
                inv += x * (1 - bit[r-1, d])
            descent = x * (1 - bit[r-1, c])
            inv -= (rows[r] - c - 1) * descent
            maj += sum(w > c for w in rows[r:]) * descent
    ns = sum(r*w for r, w in enumerate(rows))
    assert inv.min() >= 0 and maj.max() <= ns
    return twos.astype(np.int64), inv, ns-maj, ns

histograms = {}
print("m k r | first_degree last_degree gaps negatives | first_coeff last_coeff min_nonzero | value_at_1")
for m in range(5, 9):
    lam = (m, 4, 3, 2, 1)
    n = sum(lam)
    twos, inv, comaj, ns = filling_statistics(lam)
    for k in (2, 3, 5):
        d = inv + k*comaj
        width = int(d.max()) + 1
        H = np.bincount(twos*width + d, minlength=(n+1)*width).reshape(n+1, width)
        histograms[f"m{m}_k{k}"] = H
        assert np.array_equal(H, H[::-1])
        assert H.sum(axis=1).tolist() == [comb(n, j) for j in range(n+1)]
        R = [Poly.from_list(row[::-1].tolist(), t, domain=ZZ) for row in H]
        assert R[0] == T**(k*ns)

        # Invert vertical-strip Pieri, equations (6.5)-(6.6).
        U = []
        for a in range(n//2 + 1):
            U.append(R[a] - sum((gaussian(n-2*v, a-v)*U[v] for v in range(a)), zero))

        for r in (n//2, n//2-1):
            s = n-2*r
            # Independently form the alternating elementary expansion (7.2)
            # via F_j = G_j - G_{j+1}, including F_r = 1 for s = 0.
            G = [(-1)**i * T**comb(i+1, 2) * gaussian(s+i, i)
                 for i in range(r, -1, -1)] + [zero]
            F = [G[j] - G[j+1] for j in range(r+1)]
            assert sum((F[j]*R[j] for j in range(r+1)), zero) == U[r]
            b = poch(r)*poch(s)
            numerator, denominator = b*U[r], (one-T)**n
            P = numerator.exquo(denominator)
            assert P.domain == ZZ and P*denominator == numerator
            coeff = {i: int(c) for (i,), c in P.as_dict().items()}
            if not coeff:
                print(m, k, r, "| identically zero")
                continue
            lo, hi = min(coeff), max(coeff)
            neg = sorted(i for i, c in coeff.items() if c < 0)
            print(m, k, r, "|", lo, hi, hi-lo+1-len(coeff), len(neg),
                  "|", coeff[lo], coeff[hi], min(coeff.values()), "|", sum(coeff.values()))
            if neg:
                h = neg[0]
                parts = [
                    sum(int(c)*comb(n-1+h-i, n-1)
                        for (i,), c in (b*F[j]*R[j]).as_dict().items() if i <= h)
                    for j in range(r+1)
                ]
                assert sum(parts) == coeff[h]
                print("WITNESS lambda, mu, k, degree, coefficient:",
                      lam, (2,)*r + (1,)*s, k, h, coeff[h])
                print("signed contributions in j=0,...,r order:", parts)

with NamedTemporaryFile(prefix="two_column_R_", suffix=".npz", delete=False) as f:
    np.savez_compressed(f, **histograms)
    print("Retained histograms:", f.name, "; entry [j,d] is [t^d]R_j.")
```
