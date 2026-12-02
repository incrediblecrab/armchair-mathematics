```python
from itertools import groupby

B = 10**6
mask = (1 << (B + 1)) - 1
target = mask ^ 3  # Bits 2 through B, inclusive.

def A(k):
    return k * (5*k + 1) // 2

terms = [(0, 0)]
for sign in (-1, 1):
    k = sign
    while (a := A(k)) <= B:  # Strictly increasing along each ray.
        terms.append((k, a))
        k += sign

values = {a for k, a in terms}
single = 0
for a in values:
    single |= 1 << a

D = 0
for a in values:
    D |= (single << a) & mask

X = sorted(((k, a) for k, a in terms if 2*a <= B), key=lambda t: abs(t[0]))
print("B, distinct A values, distinct pair sums <= B, eligible x:",
      B, len(values), D.bit_count(), len(X))

represented = 0
for radius, group in groupby(X, key=lambda t: abs(t[0])):
    for k, a in group:
        represented |= (D << (2*a)) & mask
    if radius in {0, 1, 2, 4, 8, 16, 32, 64, 128, 256, abs(X[-1][0])}:
        print("max |x|, gaps in [2,B]:", radius, (target & ~represented).bit_count())

missing = mask ^ represented
print("represented in [2,B]:", (represented & target).bit_count())
print("missing in [0,B]:", missing.bit_count())
while missing:
    bit = missing & -missing
    n = bit.bit_length() - 1
    residuals = [(k, n - 2*a) for k, a in X if 2*a <= n]
    assert all(((D >> r) & 1) == 0 for k, r in residuals)
    print("gap:", n, "all (x, residual) with residual >= 0; none in A+A:", residuals)
    missing ^= bit
```
