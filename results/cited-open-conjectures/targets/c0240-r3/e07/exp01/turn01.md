```python
from itertools import combinations
from math import comb

print("h  min_unwitnessed_union  number_of_minimizers  max_radius  family_size  canonical_size")
for h in range(1, 7):
    n, m = 6*h, 3*h
    X = set(range(0, n, 2))
    D = X - {0, 2*h}
    B = set(range(n)) - D
    full = (1 << m) - 1

    # Bit i represents residue 2i. A union of holes blocks shift t
    # precisely when it meets (B+t) intersected with X.
    omissions = [
        sum(1 << (x//2) for x in X if (x-t) % n in B)
        for t in range(n)
    ]
    edges = {
        (1 << a) | (1 << b)
        for i in range(h)
        for a, b in combinations((i, i+h, i+2*h), 2)
    }
    assert set(omissions[::2]) == edges and len(edges) == 3*h
    assert set(omissions[1::2]) == {full}

    patterns = set(omissions)
    blocked = [0] * (m+1)
    for u in range(1 << m):
        if all(u & o for o in patterns):
            blocked[u.bit_count()] += 1
    tau = next(s for s, count in enumerate(blocked) if count)
    k = (tau-1)//2
    assert (tau, blocked[tau], k) == (2*h, 3**h, h-1)

    # Explicit failing pair at the next radius, checked in the original group.
    H = set(range(0, 2*h, 2))
    K = {x + 2*h for x in H}
    assert all(any((b+t) % n in H | K for b in B) for t in range(n))

    size = sum(comb(m, j) for j in range(k+1))
    print(h, tau, blocked[tau], k, size, 1 << len(D))

def ball(h):
    term = total = 1
    for j in range(1, h):
        term = term * (3*h-j+1) // j
        total += term
    return total

A = [0] + [ball(h) for h in range(1, 258)]
for h in range(1, 257):
    # Pascal convolution: check the exact decrement of the normalized count.
    gap = 8*A[h] - A[h+1]
    assert gap * (2*h+1)*(2*h+2) == (5*h*h+h-2)*comb(3*h, h)
    assert gap > 0
print("Strict ratio decrease verified for h=1..256; initial ratio = 1/2.")
print("h  floor(10^6 * ball(h)/binom(3h,h))")
for h in (8, 32, 128, 256):
    print(h, 10**6 * A[h] // comb(3*h, h))
```
