```python
from collections import Counter
from itertools import combinations
from math import gcd

def rot(x, t, n):
    t %= n
    return ((x << t) & ((1 << n) - 1)) | (x >> (n - t))

def runs(x, n):
    return (x & ~rot(x, 1, n)).bit_count()

def points(x):
    return tuple(i for i in range(x.bit_length()) if x >> i & 1)

def direct_count(windows):
    omissions = set()
    for w in windows:
        x = w
        while True:
            omissions.add(x)
            if not x:
                break
            x = (x - 1) & w
    return len(omissions)

# If T is covered by two adjacent pairs, T-T is covered by three
# cyclic intervals of length <= 3. Thus a passing step of order m >= 5
# needs min(m,13) <= 9 and gcd(n,d) <= 2, giving n <= 18.
# Independently enumerate this finite range without the placement generator.
tested = Counter()
critical = Counter()
exceptions = []
rows = []
for n in range(4, 19):
    for c in range(2, n - 1):
        for a in range(1, c // 2 + 1):
            b = c - a
            for g in range(1, (n-c) // 2 + 1):
                C = (1 << a) - 1 | (((1 << b) - 1) << (a+g))
                copies_C = [rot(C, j, n) for j in range(n)]
                for r in (1, 2):
                    if c <= r:
                        continue
                    shapes = set()
                    for holes in combinations(points(C), r):
                        D = C ^ sum(1 << x for x in holes)
                        if runs(D, n) <= 2:
                            shapes.add(min(rot(D, j, n) for j in range(n)))
                    for D in shapes:
                        copies = [rot(D, j, n) for j in range(n)]
                        T = [j for j, w in enumerate(copies) if not w & ~C]
                        tested[r] += 1
                        if r == 1:
                            assert len(T) <= 2
                        else:
                            covered = any(
                                set(T) <= {u, (u+1) % n, v, (v+1) % n}
                                for u in T for v in T
                            )
                            if not covered:
                                exceptions.append((n, points(C), points(D), tuple(T)))
                        diff = {(u-v) % n for u in T for v in T}
                        for d in range(1, n // 2 + 1):
                            if any(k*d % n not in diff for k in range(7)):
                                continue
                            W = {copies[k*d % n] for k in range(7)}
                            if len(W) < (3 if r == 1 else 5):
                                continue  # union bound alone rules out a strict win
                            assert all(any(not (u | v) & ~h for h in copies_C)
                                       for u in W for v in W)
                            N = direct_count(W)
                            critical[r, len(W), N == 1 << c, N > 1 << c] += 1
                            if r == 2 or N > 1 << c:
                                rows.append((n, points(C), points(D), d,
                                             tuple(T), len(W), N, 1 << c))

print("Normalized (C,D) tested by slack:", dict(tested))
print("Exceptions to two-adjacent-pair cover of T:", exceptions)
print("Counts (slack, distinct windows, equality, strict win):", dict(critical))
print("Rows (n,C,D,d,T,distinct,N,benchmark):")
for row in rows:
    print(row)
```
