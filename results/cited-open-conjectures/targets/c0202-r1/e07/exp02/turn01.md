```python
import numpy as np
from collections import Counter

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    r = 0
    while x:
        r ^= x
        x >>= 1
    return r

def rotations(x, n):
    for _ in range(n):
        yield x
        x = ((x << 1) & ((1 << n) - 1)) | (x >> (n - 1))

def period(x, n):
    return next(i for i, y in enumerate(rotations(x, n), 1)
                if i == n or ((y << 1) & ((1 << n) - 1)) | (y >> (n - 1)) == x)

def root_parity(x, p):
    return (x & ((1 << p) - 1)).bit_count() % 2

def lift(x, q, d):
    # A = 0^(d-1)1, B = 0^(d-2)11.
    y = 0
    for j in reversed(range(q)):
        y = (y << d) | (1 if (x >> j) & 1 else 3)
    return y

def first_ranks_in_interval(n, lo, hi):
    # Scan *every integer rank*, without assuming any block structure.
    found = []
    mask = (1 << n) - 1
    for start in range(lo, hi + 1, 1 << 16):
        t = np.arange(start, min(hi + 1, start + (1 << 16)), dtype=np.uint32)
        x = t ^ (t >> 1)
        keep = np.ones(t.size, dtype=bool)
        for _ in range(1, n):
            x = ((x << 1) & mask) | (x >> (n - 1))
            s = x.copy()
            k = 1
            while k < n:
                s ^= s >> k
                k *= 2
            keep &= s >= t
        found.extend(map(int, t[keep]))
    return found

def distances(x, y, n):
    return (x ^ y).bit_count(), min((x ^ z).bit_count() for z in rotations(y, n))

totals = Counter()
for q in range(2, 9):
    mask = (1 << q) - 1
    base = []
    for r in range(1, 1 << q):
        x = gray(r)
        orbit = list(rotations(x, q))
        ranks = list(map(rank, orbit))
        if min(ranks) == r:
            z = (x >> 1) | ((x & 1) << (q - 1))
            assert x & 1 and rank(z) == max(ranks) == mask - (r // 2), (q, r, ranks)
            base.append(x)
    base.append(0)
    for d in range(3, 25 // 2 + 1):
        n = q * d
        if n > 24:
            continue
        lo = rank(lift(1 << (q - 1), q, d))
        hi = rank(lift(0, q, d))
        actual = first_ranks_in_interval(n, lo, hi)
        predicted = [rank(lift((x >> 1) | ((x & 1) << (q - 1)), q, d)) for x in base]
        assert actual == predicted, (q, d, sorted(set(actual) ^ set(predicted))[:10])
        words = list(map(gray, actual))
        bad = []
        for i, (x, y) in enumerate(zip(base, words)):
            p, P = period(x, q), period(y, n)
            assert P == d*p and root_parity(x, p) == root_parity(y, P), (q, d, i, p, P)
            if i + 1 == len(base):
                continue
            delta = distances(y, words[i+1], n)
            assert delta == distances(x, base[i+1], q), (q, d, i, delta)
            if delta[0] != 1 or delta[1] != 1:
                exempt = p < q and root_parity(x, p) == 1
                bad.append((i == len(base)-2, exempt, *delta))
        summary = Counter(bad)
        totals["intervals"] += 1
        totals["integer_ranks_scanned"] += hi-lo+1
        totals["first_occurrences"] += len(actual)
        totals["pairs"] += len(actual)-1
        totals["interior_display_misses"] += sum(not last and a != 1 for last, ex, a, b in bad)
        totals["terminal_display_misses"] += sum(last and a != 1 for last, ex, a, b in bad)
        totals["nonexempt_display_misses"] += sum(not ex and a != 1 for last, ex, a, b in bad)
        totals["nonexempt_graph_misses"] += sum(not ex and b != 1 for last, ex, a, b in bad)
        if d == 3:
            print("q,d,n,lo,hi,firsts =", q,d,n,lo,hi,len(actual),
                  "misses (last,exempt,display,graph):", dict(summary))
print("TOTAL", dict(totals))
```
