```python
from math import isqrt

N = 1_000_000
K = isqrt(N // 2)
mask = (1 << (N + 1)) - 1

def A(k):
    return k * (5*k + 1) // 2

# A(k) - 2*k*k = k*(k+1)/2 >= 0 for every integer k.
S = {A(k) for k in range(-K, K + 1) if A(k) <= N}
values = sorted(S)
B = sum(1 << a for a in values)

C = 0
for a in values:
    C |= (B << a) & mask

D = 0
for a in values:
    if 2*a > N:
        break
    D |= (C << (2*a)) & mask

missing = mask ^ D
assert D & 1 and missing & 2
print("N, K, |S|, |(S+S) through N|:", N, K, len(S), C.bit_count())
print("Represented in [2,N]:", (D >> 2).bit_count(), "out of", N - 1)
print("Omissions in [0,N]:", missing.bit_count())
while missing:
    bit = missing & -missing
    n = bit.bit_length() - 1
    missing ^= bit
    certificate = []
    for a in values:
        if 2*a > n:
            break
        r = n - 2*a
        intersection = sorted(b for b in values if b <= r and r-b in S)
        assert not intersection
        certificate.append((a, intersection))
    print("Omitted n:", n, "certificate (a, S intersect (n-2a-S)):", certificate)
```
