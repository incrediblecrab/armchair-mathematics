```python
from collections import Counter
from functools import lru_cache
from math import gcd
from random import Random
from time import monotonic

# A successful screen certifies surplus <= 0, not just |I| <= 2^(n-b):
# in each coset of the binary row code, any two distinct subsets disagree
# somewhere on every B+t. A coset meeting I thus contributes at least
# 2^b-1 distinct subsets to N(I). The full star attains surplus zero.
# A basis on the complement works by binary code duality.

def positions(m):
    while m:
        u = m & -m
        yield u.bit_length() - 1
        m ^= u

def rank(cols):
    piv = {}
    for x in cols:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return len(piv)

@lru_cache(None)
def tables(d):
    size = 1 << d
    full = (1 << size) - 1
    swaps = [(1 << j, full // ((1 << (1 << j)) + 1)) for j in range(d)]
    return full, [[swaps[j] for j in positions(x)] for x in range(size)]

def certify(n, m, tries=12):
    B = list(positions(m))
    d = len(B)
    size = 1 << d
    full, swaps = tables(d)
    windows = [[(i+t) % n for i in B] for t in range(n)]
    incident = [[t for t, w in enumerate(windows) if i in w] for i in range(n)]
    fixed = dict(zip(B, range(d)))
    free = [i for i in range(n) if i not in fixed]
    initial, left = [], []
    for w in windows:
        h, k = 1, 0
        for i in w:
            if i in fixed:
                h |= h << (1 << fixed[i])
            else:
                k += 1
        initial.append(h)
        left.append(k)

    rng = Random((n << n) + m)
    for attempt in range(1, tries + 1):
        spans, todo = initial.copy(), left.copy()
        order = free.copy()
        rng.shuffle(order)
        cols = [0] * n
        for i, j in fixed.items():
            cols[i] = 1 << j
        for i in order:
            forbidden = 0
            for t in incident[i]:
                forbidden |= spans[t]
            allowed = full ^ forbidden
            if not allowed:
                break
            for _ in range(5):
                x = rng.randrange(1, size)
                if allowed & (1 << x):
                    break
            else:
                tail = allowed >> rng.randrange(size)
                # Choose a cyclic successor of a fresh random position.
                start = rng.randrange(size)
                tail = allowed >> start
                x = (start + (tail & -tail).bit_length() - 1 if tail
                     else (allowed & -allowed).bit_length() - 1)
            cols[i] = x
            for t in incident[i]:
                todo[t] -= 1
                if todo[t]:
                    h = spans[t]
                    for k, lo in swaps[x]:
                        h = ((h & lo) << k) | ((h >> k) & lo)
                    spans[t] |= h
        else:
            assert all(rank(cols[i] for i in w) == d for w in windows)
            return attempt, cols
    return 0, None

def reps(n):
    limit = (1 << n) - 1
    units = [a for a in range(1, n) if gcd(a, n) == 1]
    seen = set()
    for m in range(1, limit, 2):
        if not 4 <= m.bit_count() <= n//2 or m in seen:
            continue
        p = list(positions(m))
        for a in units:
            h = sum(1 << ((a*i) % n) for i in p)
            for _ in range(n):
                if h & 1:
                    seen.add(h)
                h = ((h << 1) & limit) | (h >> (n-1))
        yield m

start = monotonic()
for n in range(8, 23):
    checked, failed, attempts = Counter(), Counter(), Counter()
    survivors = []
    complete = True
    for m in reps(n):
        if monotonic() - start > 215:
            complete = False
            break
        d = m.bit_count()
        checked[d] += 1
        a, cols = certify(n, m)
        if a:
            attempts[a] += 1
        else:
            failed[d] += 1
            if len(survivors) < 30:
                survivors.append((m, tuple(positions(m))))
    print("n", n, "complete", complete, "classes by smaller size", sorted(checked.items()),
          "certificates", sum(attempts.values()), "unresolved", sorted(failed.items()),
          "unresolved examples", survivors, flush=True)
    if not complete:
        break
```
