```python
from itertools import combinations
from collections import Counter
import random

def independent(cols, I):
    piv = [0] * 11
    for j in I:
        x = cols[j]
        while x and piv[x.bit_length()]:
            x ^= piv[x.bit_length()]
        if not x:
            return False
        piv[x.bit_length()] = x
    return True

def powers(p, n):
    a = [1]
    for _ in range(n):
        v = a[-1] << 1
        a.append(v ^ p if v & 1024 else v)
    return a

def greedy_columns(H, n, seed):
    rng = random.Random(seed)
    incident = [[j for j, h in enumerate(H) if i in h] for i in range(n)]
    for attempt in range(1, 101):
        order = list(range(n))
        rng.shuffle(order)
        span = [{0} for h in H]
        a = [0] * n
        for i in order:
            forbidden = set().union(*(span[j] for j in incident[i]))
            if len(forbidden) == 1024:
                break
            c = rng.randrange(1, 1024)
            while c in forbidden:
                c = rng.randrange(1, 1024)
            a[i] = c
            for j in incident[i]:
                span[j].update([z ^ c for z in span[j]])
        else:
            assert all(independent(a, h) for h in H)
            return attempt, a
    return None

for n in (29, 31):
    pairs = list(combinations(range(9, n), 2))
    arr = {p: powers(p, n) for p in range(1025, 2048, 2)}
    if n == 31:
        arr = {p: a for p, a in arr.items() if a[n] == 1}
    covers = {p: set() for p in arr}
    allhosts = {}
    for pair in pairs:
        D = (0, 1, 2, 3, 5, 6, 7, 8) + pair
        H = [tuple((i + h) % n for i in D) for h in range(n)]
        allhosts[pair] = H
        # Between wrap events all columns advance by the same invertible map.
        events = [H[(-i) % n] for i in D] if n == 29 else H[:1]
        for p, a in arr.items():
            if all(independent(a, h) for h in events):
                covers[p].add(pair)

    remaining = set(pairs)
    portfolio = []
    ranks_checked = 0
    while remaining:
        p = max(covers, key=lambda p: len(remaining & covers[p]))
        take = remaining & covers[p]
        if not take:
            break
        for pair in take:
            assert all(independent(arr[p], h) for h in allhosts[pair])
            ranks_checked += n
        portfolio.append((p, len(take)))
        remaining -= take
    print("order", n, "polynomial portfolio (p,new targets)", portfolio,
          "polynomial certificates per target",
          sorted(Counter(sum(pair in c for c in covers.values()) for pair in pairs).items()),
          flush=True)
    attempts, misses, example = [], [], None
    for r, s in sorted(remaining):
        out = greedy_columns(allhosts[r, s], n, (n << 16) | (r << 8) | s)
        if out is None:
            misses.append((r, s))
        else:
            attempt, a = out
            attempts.append(attempt)
            ranks_checked += n
            if example is None:
                example = (r, s, a)
    print("order", n, "non-polynomial certificates", len(attempts),
          "attempt histogram", sorted(Counter(attempts).items()),
          "example", example, "unresolved", misses,
          "all-host rank-10 checks for selected certificates", ranks_checked, flush=True)
```
