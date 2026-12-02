```python
from math import isqrt

B = 1_000_000

def A(j):
    return j * (5*j + 1) // 2

# 40*A(j) + 1 = (10*j + 1)**2. All summands of P are nonnegative.
r = isqrt(40*B + 1)
lo, hi = -((r + 1) // 10), (r - 1) // 10
S = sorted({A(j) for j in range(lo, hi + 1)})
mask = (1 << (B + 1)) - 1

single = sum(1 << s for s in S)
pairs = 0
for s in S:
    pairs |= (single << s) & mask

represented = 0
for s in S:
    if 2*s > B:
        break
    represented |= (pairs << (2*s)) & mask

missing = mask ^ represented
print("B, j_min, j_max, |S_B|:", B, lo, hi, len(S))
print("Distinct pair sums <= B:", pairs.bit_count())
print("Represented in [2,B]:", (represented >> 2).bit_count(), "of", B - 1)
print("Missing in [0,B]:", missing.bit_count())
assert represented & 1 and missing & 2

while missing:
    bit = missing & -missing
    n = bit.bit_length() - 1
    missing ^= bit

    # Independent check: A(-k) <= A(k), and both increase for k >= 1.
    local = {0}
    k = 1
    while A(-k) <= n:
        local.add(A(-k))
        if A(k) <= n:
            local.add(A(k))
        k += 1
    pair_sums = {u + v for u in local for v in local if u + v <= n}
    targets = {n - 2*s for s in local if 2*s <= n}
    intersection = pair_sums & targets
    print("Miss n, |S_n|, |pair sums <= n|, |targets|, intersection:",
          n, len(local), len(pair_sums), len(targets), sorted(intersection))
    assert not intersection
```
