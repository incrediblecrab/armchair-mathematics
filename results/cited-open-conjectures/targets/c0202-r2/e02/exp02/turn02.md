```python
from itertools import combinations, pairwise
from collections import Counter
from math import comb

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    for j in (1, 2, 4, 8, 16, 32, 64):
        x ^= x >> j
    return x

def projected(n):
    ranks = []
    for k in range(2, 6):
        start = len(ranks)
        for p in range(k - 1, n):
            cap = n - p  # leading zero-run length plus one
            if p > (k - 1) * cap:
                break
            for mid in combinations(range(1, p), k - 2):
                pos = (0,) + mid + (p,)
                jumps = tuple(v - u for u, v in pairwise(pos))
                if max(jumps) > cap:
                    continue
                x = sum(1 << v for v in pos)
                t = rank(x)
                if all(rank((x >> v) | ((x % (1 << v)) << (n - v))) >= t
                       for v, d in zip(pos[1:], jumps) if d == cap):
                    ranks.append(t)
        assert (len(ranks) - start) * n == comb(n, k)
    return sorted(ranks)

def canonical(t, n):
    x = gray(t)
    if not (x & 1):
        return x == 0
    rest = x - 1
    while rest:
        bit = rest & -rest
        j = bit.bit_length() - 1
        y = (x >> j) | ((x & (bit - 1)) << (n - j))
        if rank(y) < t:
            return False
        rest -= bit
    return True

def interval_occupied(n, lo, hi):
    # Forbid every Gray prefix that first falls below lo at its last bit.
    # A cyclic word avoids these patterns iff ALL its rotation ranks are >= lo.
    p = tuple(map(int, f"{gray(lo):0{n}b}"))
    fail = [0] * (n + 1)
    for i in range(1, n):
        j = fail[i]
        while j and p[j] != p[i]:
            j = fail[j]
        fail[i + 1] = j + (p[j] == p[i])
    tr = [[n] * (n + 1) for _ in range(2)]  # n is the dead state
    for q in range(n):
        for bit in (0, 1):
            fallback = tr[bit][fail[q]] if q else 0
            if fallback == n:
                continue
            if p[q] == bit:
                tr[bit][q] = q + 1 if q + 1 < n else fail[n]
            elif not ((lo >> (n - 1 - q)) & 1):
                tr[bit][q] = fallback

    # Boolean path relations: row q is a bitset of possible final states.
    # Work backward through the common rank prefix and bounded suffix.
    m = (lo ^ hi).bit_length()
    gh = gray(hi)
    free = tight = [1 << i for i in range(n)] + [0]
    for j in range(m):
        b = (gh >> j) & 1
        if (hi >> j) & 1:
            tight = [tight[d] | free[e] for d, e in zip(tr[b], tr[1 - b])]
        else:
            tight = [tight[d] for d in tr[b]]
        if j + 1 < m:
            free = [free[d] | free[e] for d, e in zip(*tr)]
    for j in range(m, n):
        tight = [tight[d] for d in tr[(gh >> j) & 1]]
    # A live closed walk spells a circular word. Its minimum rank is in
    # [lo, hi]; conversely every canonical rank there gives a closed walk.
    return any((row >> i) & 1 for i, row in enumerate(tight))

# Check the cyclic gap oracle against the literal definition on every
# interval at a small length, including both constants and singleton gaps.
n = 6
prefix = [0]
for t in range(1 << n):
    x = gray(t)
    ok = all(rank(((x << j) % (1 << n)) | (x >> (n - j))) >= t for j in range(n))
    prefix.append(prefix[-1] + ok)
for lo in range(1 << n):
    for hi in range(lo, 1 << n):
        assert interval_occupied(n, lo, hi) == (prefix[hi + 1] != prefix[lo])

for n in (83, 97):
    ranks = projected(n)
    methods, sides = Counter(), Counter()
    occupied = []
    for a, b in pairwise(ranks):
        wa, wb = gray(a).bit_count(), gray(b).bit_count()
        keys = ([(wa, "+")] if wa in (3, 4) else []) + ([(wb, "-")] if wb in (3, 4) else [])
        if not keys:
            continue
        assert (gray(a) ^ gray(b)).bit_count() == 1
        if b == a + 1:
            method, hit = "unit", False
        elif b - a <= 64:
            method = "direct"
            hit = any(canonical(t, n) for t in range(a + 1, b))
        else:
            method = "cyclic_DFA"
            hit = interval_occupied(n, a + 1, b - 1)
        methods[method] += 1
        for key in keys:
            sides[key, hit] += 1
        if hit:
            occupied.append((a, b, wa, wb))
    print("n", n, "distinct projected gaps by method", dict(methods),
          "anchor sides by ((weight, direction), open gap occupied)", dict(sides),
          "occupied gap count", len(occupied), "first examples", occupied[:6], flush=True)
```
