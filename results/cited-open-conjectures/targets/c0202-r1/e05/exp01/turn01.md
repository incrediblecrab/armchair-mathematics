```python
from collections import Counter
from functools import reduce
from itertools import chain

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    t = 0
    while x:
        t ^= x
        x >>= 1
    return t

def rotate(x, k, n):
    return ((x << k) & ((1 << n) - 1)) | (x >> (n - k))

def ranks(t, n):
    x = gray(t)
    return [rank(rotate(x, k, n)) for k in range(n)]

def candidates(n, q):
    # q=v2(c), h=n-q (one-indexed). A=c-2 and I=c+1 have
    # identical rank digits before h and complementary digits from h on.
    h = n - q
    out = set()
    for s in range(2, q):
        # If a left shift k lowers I, k=n-1 is impossible (last Gray bit 1).
        # For k<=n-2, rotated B=c+2 must exceed rotated I. Their first
        # differing rank digit is at n-1-k, forcing I's kth rank digit 0.
        # If k<h, rotated A < rotated I first differ at h-k, impossible:
        # both would lie in [A,I), whose ranks share h-1 prefix digits.
        # k=h is excluded by I's hth digit 1. Thus s=n-k is in [2,q-1].
        #
        # A and I differ in Gray bit h only. After rotating right by s
        # they still agree before h (the flip moves to h+s). Since rotated
        # A >= A and rotated I < I, their common h-1 prefix must equal
        # the original prefix. In Gray bits this forces that prefix to
        # repeat I's last s bits, 0^(s-1)1. Convert it back to rank bits.
        p = 0
        for j in range(1, h):
            p = (p << 1) | ((j // s) & 1)
        c = ((p << 1) | 1) << q
        if 0 < c - 2 < c + 2 < 1 << (n - 1):
            out.add(c)
    return out

def raw_hit(n, c):
    return (min(ranks(c-2, n)) == c-2
            and min(ranks(c+2, n)) == c+2
            and min(ranks(c+1, n)) < c+1)

def certificate(n, c):
    a, b = c-2, c+2
    x, y = gray(a), gray(b)
    ar, br = ranks(a, n), ranks(b, n)
    assert min(ar) == a and min(br) == b
    interior = []
    for t in range(a+1, b):
        rr = ranks(t, n)
        k = next(k for k, u in enumerate(rr) if u < t)
        interior.append((t, k, rr[k]))
    period = next(d for d in range(1, n+1) if rotate(x, d, n) == x)
    root = format(x, f"0{n}b")[:period]
    dist = min((x ^ rotate(y, k, n)).bit_count() for k in range(n))
    assert dist == (x ^ y).bit_count() == 2
    return dict(n=n, c=c, A=format(x, f"0{n}b"), B=format(y, f"0{n}b"),
                A_rotation_ranks=ar, B_rotation_ranks=br,
                interior_lowering=(interior), primitive_root=root,
                exempt=(period < n and root.count("1") % 2 == 1),
                min_rotational_distance=dist)

# Independent exhaustive controls for the same five-rank predicate.
for n in range(4, 17):
    brute = {c for c in range(4, (1 << (n-1))-2, 4) if raw_hit(n, c)}
    pool = set(chain.from_iterable(candidates(n, q) for q in range(2, n-1)))
    assert brute == {c for c in pool if raw_hit(n, c)}, (n, brute - pool)
print("Candidate reduction matches unrestricted enumeration at n=4..16.")

for n in (53, 38):
    stats = {"32 mod 64": Counter(), "remaining": Counter()}
    hits = []
    for q in [5] + [j for j in range(2, n-1) if j != 5]:
        bucket = stats["32 mod 64" if q == 5 else "remaining"]
        cs = candidates(n, q)
        bucket["shift_parameters"] += max(0, q-2)
        bucket["distinct_c"] += len(cs)
        for c in sorted(cs):
            if min(ranks(c-2, n)) != c-2 or min(ranks(c+2, n)) != c+2:
                continue
            bucket["both_endpoints_minimal"] += 1
            if min(ranks(c+1, n)) < c+1:
                cert = certificate(n, c)
                hits.append(cert)
                bucket["raw_hits"] += 1
                bucket["nonexempt_hits"] += int(not cert["exempt"])
    print("n =", n, {key: dict(val) for key, val in stats.items()})
    for cert in hits:
        print(cert)
```
