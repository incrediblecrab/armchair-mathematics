```python
from bisect import bisect_left
from collections import Counter
from functools import lru_cache
import numpy as np

def rank(x):
    r = 0
    while x:
        r ^= x
        x >>= 1
    return r

def minimum(x, n):
    mask = (1 << n) - 1
    best = rank(x)
    for _ in range(1, n):
        x = ((x << 1) & mask) | (x >> (n - 1))
        best = min(best, rank(x))
    return best

def counter(n, fixed):
    @lru_cache(None)
    def ge(t):
        # Counts, unsigned and even-minus-odd, of necklaces with minimum >= t.
        assert 0 <= t <= 1 << n
        if t == 1 << n:
            return 0, 0
        if t == 0:
            total = sum(c * (1 << d) for d, c in fixed)
            assert total % n == 0 and all((n // d) % 2 for d, _ in fixed)
            return total // n, 0
        digits = format(t, f"0{n}b").rstrip("0")
        L = len(digits)
        h = int(digits, 2)
        w = format(h ^ (h >> 1), f"0{L}b")
        M = np.zeros((L, L), dtype=np.int64)
        S = M.copy()
        for i in range(L):
            p = w[:i]
            borders = [k for k in range(i + 1) if p.endswith(w[:k])]
            for b in "01":
                # A first mismatch at a 1 digit of the threshold rank is lower.
                if any(digits[k] == "1" and w[k] != b for k in borders):
                    continue
                q = p + b
                j = next(k for k in range(min(i + 1, L - 1), -1, -1)
                         if q.endswith(w[:k]))
                M[i, j] += 1
                S[i, j] += 1 if b == "0" else -1
        out = []
        for A in (M, S):
            v = sum(c * int(np.linalg.matrix_power(A, d).trace()) for d, c in fixed)
            assert v % n == 0
            out.append(v // n)
        return tuple(out)
    return ge

# Independent exhaustive control, including shorter fixed words and both constants.
ge9 = counter(9, [(9, 1), (3, 2), (1, 6)])
mins9 = {minimum(x, 9) for x in range(512)}
for t in range(513):
    a = [r for r in mins9 if r >= t]
    assert ge9(t) == (len(a), sum(1 if r % 2 == 0 else -1 for r in a))
print("n=9 signed and unsigned control: all 513 thresholds passed")

n = 49
ge = counter(n, [(49, 1), (7, 6), (1, 42)])
powers = {minimum(int(format(u, "07b") * 7, 2), n) for u in range(1, 127)}
even = sorted(r for r in powers if not r % 2)
odd = sorted(r for r in powers if r % 2)
last = rank((1 << n) - 1)
ends = sorted(odd + [last])
assert len(even) == len(odd) == 9
print("odd-root exempt minima:", odd, "constant endpoint:", last)
stats = {}
bad = []
for name, cuts in [
    ("14-bit", [q << 35 for q in range(1 << 14) if (q << 35) <= last]),
    ("even-root inclusive", even),
    ("even-root exclusive", [r + 1 for r in even]),
]:
    hist = Counter()
    longest = None
    for l in cuts:
        r = ends[bisect_left(ends, l)]
        u, s = ge(l)
        v, z = ge(r + 1)
        N, D = u - v, s - z
        assert N >= 1 and abs(D) <= N and (D - N) % 2 == 0
        hist[D] += 1
        row = (l, r, N, D)
        if longest is None or N > longest[2]:
            longest = row
        if D != -(N % 2):
            bad.append((name, row))
        if name == "even-root inclusive":
            print("even-root [cut,end], N, even-minus-odd:", *row)
    stats[name] = (len(cuts), dict(sorted(hist.items())), longest)
print("family: (intervals, imbalance histogram, longest by necklace count)", stats)
print("mismatches:", len(bad), "first:", bad[:4])
```
