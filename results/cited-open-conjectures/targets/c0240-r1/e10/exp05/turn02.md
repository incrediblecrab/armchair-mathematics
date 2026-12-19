```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
from functools import reduce
from operator import and_

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def subsets(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y - 1) & x

def quotient(H, P, n, k):
    # For any rank-k space choose information coordinates P. At each
    # P-pattern the remaining fiber is an XOR translate of the same family.
    # Compressing all non-P coordinates sends all these fibers to the same
    # downset: compression at i erases flip i and commutes with other flips.
    # Thus it suffices to test a free coordinate cube on P. Pairwise unions
    # must then fit in hosts containing P, including for self-pairs.
    t = len(H)
    full = (1 << t) - 1
    cap = 1 << (10 - k)
    if t <= 2:
        # Pairwise intersecting nonempty masks on <=2 labels share a label.
        return None, 0, 0

    meet = [(1 << n) - 1] * (1 << t)
    weight = [0] * (1 << t)
    for m in range(1, 1 << t):
        b = m & -m
        meet[m] = meet[m ^ b] & H[b.bit_length() - 1]
        weight[m] = 1 << (meet[m].bit_count() - k)
    for i in range(t):
        b = 1 << i
        for m in range(1, 1 << t):
            if not m & b:
                weight[m] -= weight[m | b]
    assert all(w >= 0 for w in weight)
    assert all(sum(weight[m] for m in range(1, 1 << t) if m >> i & 1) == cap
               for i in range(t))

    # A singleton witness mask forces every selected omission into its host.
    masks = [m for m in range(1, full + 1) if m.bit_count() >= 2 and weight[m]]
    total = sum(weight[m] for m in masks)
    if total <= cap:
        return None, total, 0
    nodes = 0

    def search(pool, target):
        nonlocal nodes
        nodes += 1
        if target <= 0:
            return []
        subtotal = sum(weight[m] for m in pool)
        if subtotal < target:
            return None
        conflicts = {m: sum(weight[z] for z in pool if not z & m) for m in pool}
        m = max(pool, key=conflicts.get)
        if conflicts[m] == 0:
            return pool
        a = search([z for z in pool if z != m and z & m], target - weight[m])
        if a is not None:
            return [m] + a
        return search([z for z in pool if z != m], target)

    chosen = search(masks, cap + 1)
    if chosen is None:
        return None, total, nodes
    R = {x for h in H for x in subsets(h & ~P)
         if sum(1 << i for i, g in enumerate(H) if not x & ~g) in chosen}
    down = sorted({y for x in R for y in subsets(x)}, key=lambda y: (y.bit_count(), y))
    R = down[:cap + 1]
    F = {x | p for x in R for p in subsets(P)}
    assert len(F) == (cap + 1) << k
    assert all(x ^ (1 << i) in F for x in F for i in bits(x))
    return F, total, nodes

def sweep(n):
    stats = {k: Counter() for k in (4, 7)}
    hist = {k: Counter() for k in stats}
    largest = {k: (0,) for k in stats}
    for r, s in combinations(range(9, n), 2):
        D = (0, 1, 2, 3, 5, 6, 7, 8, r, s)
        hosts = [sum(1 << ((v + h) % n) for v in D) for h in range(n)]
        cover = [sum(1 << h for h, g in enumerate(hosts) if g >> v & 1) for v in D]
        for k in stats:
            cache = {}
            # Translate P into D: at least one host must contain the full P.
            for J in combinations(range(10), k):
                T = reduce(and_, (cover[j] for j in J))
                hist[k][T.bit_count()] += 1
                if T in cache:
                    continue
                P = sum(1 << D[j] for j in J)
                H = [hosts[i] for i in bits(T)]
                F, multi, nodes = quotient(H, P, n, k)
                # With T fixed, removing any k common coordinates gives
                # isomorphic residual hosts; the cache key loses no cases.
                cache[T] = True
                stats[k]["distinct_tests"] += 1
                stats[k]["branch_tests"] += int(nodes > 0)
                stats[k]["nodes"] += nodes
                largest[k] = max(largest[k], (multi, r, s, tuple(D[j] for j in J)))
                if F is not None:
                    M = sorted(x for x in F if not any((x | 1 << i) in F
                               for i in range(n) if not x >> i & 1))
                    shifts = [next(i for i, h in enumerate(hosts) if not (x | y) & ~h)
                              for x, y in combinations_with_replacement(M, 2)]
                    print("CERTIFIED", n, D, "P", list(bits(P)), "count", len(F),
                          "maximal omissions", M, "pair shifts", shifts, flush=True)
                    return
    for k in stats:
        print("n", n, "rank", k, "pivot tests", sum(hist[k].values()),
              "host-count histogram", sorted(hist[k].items()), "stats", dict(stats[k]),
              "largest multihost pool (t>=3), r,s,P", largest[k], "no win", flush=True)

sweep(29)
print("n=31 skipped: all 231 targets already have cyclic binary upper certificates.")
```
