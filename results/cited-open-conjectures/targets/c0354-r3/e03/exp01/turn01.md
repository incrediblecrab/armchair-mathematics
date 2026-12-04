```python
from math import comb
from fractions import Fraction

def tail(d, r):
    # Return sum C(d,j) and sum (r-j) C(d,j), for 0 <= j <= r.
    total = excess = 0
    c = 1
    for j in range(r + 1):
        total += c
        excess += (r - j) * c
        c = c * (d - j) // (j + 1)
    return total, excess

Ls = list(range(1, 257)) + [512, 1024, 2048, 4096]
print("L | overlap size | disjoint size | gap | m*gap/disjoint")
for L in Ls:
    m, p, n = 4*L, 2*L, 8*L-1
    T, E = tail(m, L)
    b = comb(m-1, L)
    high, _ = tail(m-1, L)
    low = high - b
    C = 2 * high * low  # The two values of the shared bit swap high and low.
    D = 2 * T * tail(m-2, L-1)[0]  # One free bit.
    gap = D - C

    assert 2*C == T*T - b*b
    assert m*b == p*T + 2*E
    assert 2*m*(m-1)*gap == b*((m-p)*T + 2*(m-1)*E)
    assert gap > 0

    if L <= 2:
        X = (1 << m) - 1
        Y = X << (m-1)
        Z = ((1 << (m-2)) - 1) << m
        F = [s for s in range(1 << n)
             if (s & X).bit_count() >= 3*L and (~s & Y).bit_count() >= 3*L]
        assert len(F) == C
        assert sum((s & X).bit_count() >= 3*L and (~s & Z).bit_count() >= 3*L-1
                   for s in range(1 << n)) == D
        mins = (min((s & t).bit_count() for s in F for t in F),
                n - max((s | t).bit_count() for s in F for t in F))
        print("direct pair minima (common ones, common zeros):", L, mins)
        assert mins == (p, p)

    if L <= 4:
        print(L, C, D, gap, Fraction(m*gap, D), sep=" | ")
    if L in (16, 64, 256, 1024, 4096):
        print("L =", L, "floor(10^6 * m*gap/D) =", 10**6*m*gap//D,
              "floor(10^6 * conditional mean excess) =", 10**6*E//T)
print("Strictly positive exact gaps:", len(Ls), "of", len(Ls))
```
