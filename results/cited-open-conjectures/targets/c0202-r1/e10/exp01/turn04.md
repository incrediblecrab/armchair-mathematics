```python
# Recover the entire failure certificate without the previous run's files.
# Independently count rotation classes above a rank threshold by closed walks.
# This certifies open gaps and ordinals without using the minimum-rank BDD.
from collections import Counter
from functools import lru_cache
import hashlib
import math
import struct
import numpy as np

def gray(t):
    return t ^ (t >> 1)

def inverse(w):
    for s in (1, 2, 4, 8, 16, 32):
        w ^= w >> s
    return w

def rot(w, s, n):
    return ((w << s) & ((1 << n)-1)) | (w >> (n-s))

def minrank(w, n):
    return min(inverse(rot(w, s, n)) for s in range(n))

@lru_cache(None)
def multiplicities(n):
    return Counter(math.gcd(n, s) for s in range(n))

@lru_cache(None)
def ge(n, t):
    """Number of necklaces, constants included, of minimum rank >= t."""
    if t == 1 << n:
        return 0
    assert 0 <= t < 1 << n
    w = format(gray(t), f"0{n}b")
    digits = format(t, f"0{n}b")

    # A rotation is below t iff its first differing Gray bit is at an
    # index where t's rank digit is 1. Forbid exactly those word prefixes.
    forbidden = tuple(w[:i] + ("1" if w[i] == "0" else "0")
                      for i in range(n) if digits[i] == "1")
    prefixes = {w[:i]: i for i in range(n)}
    M = np.zeros((n, n), dtype=np.int64)
    for prefix, j in prefixes.items():
        for bit in "01":
            z = prefix + bit
            if z.endswith(forbidden):
                continue
            while z not in prefixes:
                z = z[1:]
            M[j, prefixes[z]] += 1

    # After n-1 valid symbols the longest proper-prefix suffix is fixed
    # by those symbols. Each allowed periodic labelled word therefore
    # traces exactly one closed walk, including words of smaller period.
    numerator = sum(mult * int(np.trace(np.linalg.matrix_power(M, d)))
                    for d, mult in multiplicities(n).items())
    assert numerator % n == 0
    return numerator // n

for n0 in (5, 6, 9):
    ranks = {minrank(w, n0) for w in range(1 << n0)}
    for t in range((1 << n0) + 1):
        assert ge(n0, t) == sum(r >= t for r in ranks)
print("INDEPENDENT_ORDINAL_ORACLE_OK", [5, 6, 9], flush=True)

n = 39
upper = 1 << (n-1)  # all nonconstant minima are below this
total = ge(n, 0)
assert total-2 == 14096303342 and ge(n, upper) == 1
rows = []
exceptions_to_formula = []
witnesses_by_k = Counter()
sources_by_k = Counter()
types = Counter()
for d in (3, 13):
    T = 1 << d
    q = n // d
    rep = ((1 << n)-1) // (T-1)
    roots = sorted({minrank(u, d) for u in range(1, T-1) if u.bit_count() & 1})
    for r in roots:
        x = gray(r) * rep
        a = inverse(x)
        assert a == minrank(x, n)
        assert ge(n, a)-ge(n, a+1) == 1
        # Test a compact description of the entire formerly hashed table:
        # g(a)=g_d(r)^q and g(b)=g_d(r+1)^q (word concatenation).
        y = gray(r+1) * rep
        b = inverse(y)
        if not (a < b < upper and minrank(y, n) == b and ge(n, a+1) == ge(n, b)):
            guess = b
            lo, hi = a+1, upper
            target = ge(n, lo)
            assert target > ge(n, hi)
            while hi-lo > 1:
                mid = (lo+hi)//2
                if ge(n, mid) == target:
                    lo = mid
                else:
                    hi = mid
            b, y = lo, gray(lo)
            exceptions_to_formula.append((d, r, guess, b))

        assert ge(n, a+1) == ge(n, b) == ge(n, b+1)+1
        assert minrank(y, n) == b and a < b < upper
        ordinal0 = total-ge(n, a)-1
        dist = bytes((x ^ rot(y, s, n)).bit_count() for s in range(n))
        assert dist[0] != 1
        rows.append((a, b, ordinal0, dist))
        types[d, (a^b).bit_length(), dist[0], min(dist)] += 1

        # Test the original arbitrary-b condition too, as a positive control
        # with exemption temporarily disabled for this particular source.
        # Every admissible b lies strictly before the first upward minimum flip.
        up = []
        for k in range(1, n+1):
            f = a ^ ((1 << k)-1)
            if a < f < upper and minrank(gray(f), n) == f:
                up.append(f)
        stop = min(up, default=upper)
        assert b < stop
        source_witnesses = 0
        for k in range(1, n+1):
            if (a >> (k-1)) & 1:
                continue
            base = (a >> k) << k
            lo, hi = base+(1 << (k-1)), min(base+(1 << k), stop)
            if lo < hi:
                count = ge(n, lo)-ge(n, hi)
                source_witnesses += count
                witnesses_by_k[k] += count
                sources_by_k[k] += int(count != 0)
        assert source_witnesses == ge(n, a+1)-ge(n, stop)

digest = hashlib.sha256()
for a, b, ordinal0, dist in sorted(rows):
    digest.update(struct.pack("<QQQ", a, b, ordinal0)+dist)
expected = "a976df9755c865dc48c2213a9a3afd2fc3f98a64533c1cbb9b276228efe97976"
assert len(rows) == 316 and digest.hexdigest() == expected
print("ALL_FAILURE_ROWS_REBUILT", len(rows), digest.hexdigest())
print("COUNTS_(d,highest_differing_bit,displayed_distance,min_rotation_distance)",
      sorted(types.items()))
print("EXCEPTIONS_TO_REPEATED_ROOT_SUCCESSOR_FORMULA", len(exceptions_to_formula),
      exceptions_to_formula[:3])
print("UNFILTERED_POSITIVE_CONTROL_ARBITRARY_(a,b)_WITNESSES", sum(witnesses_by_k.values()))
print("POSITIVE_CONTROL_(highest_differing_bit,distinct_sources,ordered_witness_pairs)",
      [(k, sources_by_k[k], witnesses_by_k[k]) for k in sorted(witnesses_by_k)
       if witnesses_by_k[k]])
print("THRESHOLDS_EVALUATED", ge.cache_info().currsize)
```
