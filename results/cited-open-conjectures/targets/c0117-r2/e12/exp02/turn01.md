```python
from fractions import Fraction

def stable_row(N, r):
    assert N > 0 and N >= 2*r
    b = [0] * (r + 1)
    weight = 1  # q! * binom(N, q)**2 at q = 0
    for q in range(r + 1):
        top = 2*N - 2*q - 1
        term = weight
        b[q] += term
        for j in range(1, r - q + 1):
            term = -term * (top - j + 1) // j
            b[q + j] += term
        weight = weight * (N - q)**2 // (q + 1)
    assert all(v > 0 for v in b)
    return b

assert stable_row(10, 5) == [1, 81, 2521, 38281, 296326, 1100902]

def sign(x):
    return int(x > 0) - int(x < 0)

print("c r s d sign(D) floor(10^12 R) sign(R-1) sign(R-R_previous_at_same_c)")
for c in (1, 4, 16):
    previous = None
    for r in (96, 128, 192, 256):
        s, rem = divmod(r*r, c)
        assert rem == 0
        d = 2*s - r
        lo, mid, hi = (stable_row(N, r) for N in (s-1, s, s+1))
        A = sum(lo[a] * hi[r-a] for a in range(r+1))
        B = sum(mid[a] * mid[r-a] for a in range(r+1))
        D = A - B
        R = Fraction(s*s*D, r*B)
        print(c, r, s, d, sign(D), (10**12 * R) // 1, sign(R-1),
              "-" if previous is None else sign(R-previous))
        if D < 0:
            print(f"COUNTEREXAMPLE: m=n={s}, d={d}, A={A}, B={B}, D={D}")
        previous = R
```
