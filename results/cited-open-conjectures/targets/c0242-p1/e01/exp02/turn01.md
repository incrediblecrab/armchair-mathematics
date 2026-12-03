```python
from math import comb, isqrt

lo, hi = 8194, 32768
prime = bytearray([1]) * (hi + 2)
prime[:2] = b"\0\0"
for p in range(2, isqrt(hi + 1) + 1):
    if prime[p]:
        for k in range(p * p, hi + 2, p):
            prime[k] = 0

skipped = scanned = offsets = integral = squares = 0
candidates, hits = [], []
c0 = comb(lo - 2, (lo - 2) // 2)
for n in range(lo, hi + 1, 2):
    s = n // 2
    c0 = c0 * (4 * s - 2) // s
    if any(prime[n - 2:n + 2]):
        skipped += 1
        continue
    scanned += 1
    ca = c0
    for a in range(1, s):
        ca = ca * (s - a + 1) // (s + a)
        d = 2 * ca - c0
        if d <= 0:
            break  # C_a decreases strictly; d must equal 2*C_b > 0.
        if a % 2 == 0:
            continue
        offsets += 1
        q, rem = divmod(2 * a * a * ca, d)
        if rem:
            continue
        integral += 1
        b = isqrt(q)
        if b * b != q:
            continue
        squares += 1
        if b % 2 or not a < b <= s:
            continue
        cb = comb(n, s + b)
        r0, r2 = c0 - 2 * ca + 2 * cb, a * a * ca - b * b * cb
        candidates.append((n, a, b, r0 == 0, r2 == 0))
        if r0 == r2 == 0:
            support = (s - b, s - a, s, s + a, s + b)
            moments = tuple(sum((-1)**k * comb(n, k) * k**j for k in support)
                            for j in range(4))
            assert moments == (0, 0, 0, 0)
            hits.append((n, a, b, support, r0, r2, moments))

assert c0 == comb(hi, hi // 2)
assert scanned + skipped == (hi - lo) // 2 + 1
print("prime-excluded sizes:", skipped, "scanned sizes:", scanned)
print("eligible odd offsets:", offsets, "integer quotients:", integral,
      "perfect squares:", squares)
print("admissible candidates (n,a,b,zero r0,zero r2):", candidates)
print("certified hits (n,a,b,support,r0,r2,paper moments):", hits)
```
