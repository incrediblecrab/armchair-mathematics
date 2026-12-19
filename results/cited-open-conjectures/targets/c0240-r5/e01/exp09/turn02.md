```python
from math import comb

def exact_size(n, h):
    # Every omission set is a translate of a subset of [0,h) plus at
    # most one exterior point. Count distinct labelled sets, not orbits.
    full = (1 << n) - 1
    seen = set()
    for core_subset in range(1 << h):
        for extra in [0] + [1 << x for x in range(h, n)]:
            v = core_subset | extra
            if v in seen:
                continue
            while v not in seen:
                seen.add(v)
                v = ((v << 1) & full) | (v >> (n - 1))
    return len(seen)

def pair_capacity(h, k):
    # Fix adjacent cores whose union J=[0,2h). A proper k-set D has at
    # most k-2h+1 runs of 2h consecutive positions counted by start:
    # cut at a missing point and sum max(0,run_length-2h+1).
    # Each translate containing J can cover C(k-2h,2) exterior pairs.
    s = k - 2*h
    return (s + 1) * comb(s, 2) if s >= 2 else 0

coarse = 0
direct = []
survivors = []
for n in range(1, 128):
    for h in range(1, n + 1):
        if n <= 2*h + 2:
            continue
        U = n * (n - h + 1) * (1 << h)
        k = min(n - 1, (U - 1).bit_length() - 1)
        if k < 2*h + 2 or n * comb(k, 4) < comb(n, 4):
            continue
        coarse += 1
        pairs_needed = comb(n - 2*h, 2)
        if pair_capacity(h, k) < pairs_needed:
            continue
        N = exact_size(n, h)
        k_exact = min(n - 1, (N - 1).bit_length() - 1)
        assert k_exact <= k
        direct.append((n, h, N, k_exact))
        if (k_exact >= 2*h + 2 and n * comb(k_exact, 4) >= comb(n, 4)
                and pair_capacity(h, k_exact) >= pairs_needed):
            survivors.append((n, h, N, k_exact))

print("Coarse survivors:", coarse)
print("Rejected by adjacent-core pair bound before counting:", coarse - len(direct))
print("Directly counted (n,h,N,largest strictly improving k):", direct)
print("Survivors after exact counts and necessary bounds:", survivors)
```
