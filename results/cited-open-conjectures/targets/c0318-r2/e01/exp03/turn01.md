```python
from collections import Counter
from functools import cache
from math import comb

def cat(k):
    return comb(2 * k, k) // (k + 1)

@cache
def triangulations(i, j):
    if j - i <= 1:
        return ((),)
    return tuple(
        L + R + (((i, k),) if k - i > 1 else ())
              + (((k, j),) if j - k > 1 else ())
        for k in range(i + 1, j)
        for L in triangulations(i, k)
        for R in triangulations(k, j)
    )

@cache
def fillings(d, b):
    # Local cyclic order: b block vertices, then d old neighbors.
    @cache
    def dp(i, j):
        if j - i <= 1:
            return 1
        if i >= b:  # (i,j) would be a new diagonal between old vertices
            return 0
        return sum(dp(i, k) * dp(k, j) for k in range(i + 1, j))
    w = dp(0, b + d - 1)
    r = b - 1
    assert w * (2 * r + d) == d * comb(2 * r + d, r)
    return w

def max_clique(masks, weights, seed):
    # Exact branch-and-bound. Each color class consists of pairwise
    # disjoint masks, so a clique can take at most its heaviest member.
    order = sorted((i for i in range(len(masks)) if weights[i]),
                   key=lambda i: (-weights[i],
                                  -sum(bool(masks[i] & a) for a in masks), i))
    A = [masks[i] for i in order]
    W = [weights[i] for i in order]
    adj = [sum(1 << j for j, a in enumerate(A) if j != i and a & x)
           for i, x in enumerate(A)]
    best_set = sum(1 << j for j, i in enumerate(order) if i in seed)
    best = sum(W[j] for j in range(len(A)) if best_set >> j & 1)

    def visit(P, chosen, value):
        nonlocal best, best_set
        if value > best:
            best, best_set = value, chosen
        remaining, bound, branches = P, 0, []
        while remaining:
            available, heaviest = remaining, 0
            while available:
                bit = available & -available
                v = bit.bit_length() - 1
                heaviest = max(heaviest, W[v])
                branches.append((bit, v, bound + heaviest))
                remaining ^= bit
                available = (available ^ bit) & ~adj[v]
            bound += heaviest
        for bit, v, ub in reversed(branches):
            if value + ub <= best:
                break
            visit(P & adj[v], chosen | bit, value + W[v])
            P ^= bit

    visit((1 << len(A)) - 1, 0, 0)
    S = {order[j] for j in range(len(A)) if best_set >> j & 1}
    assert sum(weights[i] for i in S) == best
    assert all(masks[i] & masks[j] for i in S for j in S)
    return best, S

for m in (7, 8):
    chords = [(i, j) for i in range(1, m) for j in range(i + 2, m)]
    bit = {e: 1 << k for k, e in enumerate(chords)}
    degree = {}
    for U in triangulations(0, m - 1):
        a = sum(bit[e] for e in U if e[0] != 0)
        d = 2 + sum(i == 0 for i, j in U)
        assert len(U) == m - 3 and a not in degree and d == m - 1 - a.bit_count()
        degree[a] = d
    assert len(degree) == cat(m - 2) and degree[0] == m - 1
    A = sorted(set(degree) - {0})
    star = {i for i, a in enumerate(A) if a & bit[1, 3]}
    print("m =", m, "bit positions (LSB first):", chords, flush=True)

    # Independently enumerate the entire singly split polygon, retaining
    # only chords between old vertices (old vertex i now has label i+1).
    direct = Counter(sum(bit[i - 1, j - 1] for i, j in T if i >= 2)
                     for T in triangulations(0, m))
    assert direct == {a: fillings(d, 2) for a, d in degree.items()}

    # Exact degree-tail maxima also bound every nondecreasing function
    # of degree, by summing tail bounds times successive weight increments.
    tails = {}
    for t in range(2, m - 1):
        weights = [int(degree[a] >= t) for a in A]
        tails[t], _ = max_clique(A, weights, star)
    print("d >= t: (t, maximum mask count, ear-star count) =",
          [(t, tails[t], sum(degree[A[i]] >= t for i in star)) for t in tails],
          flush=True)

    seen = set()
    for b in (2, 4, 8, 16):
        n = m - 1 + b
        by_d = {d: fillings(d, b) for d in range(2, m)}
        total = sum(by_d[d] for d in degree.values())
        assert total == cat(n - 2)
        weights = [by_d[degree[a]] for a in A]
        target = cat(n - 3)
        assert sum(weights[i] for i in star) == target
        assert all(by_d[t] >= by_d[t - 1] for t in range(3, m))
        upper = sum((by_d[t] - by_d.get(t - 1, 0)) * tails[t] for t in tails)
        assert upper >= target
        opt, S = (target, star) if upper == target else max_clique(A, weights, star)
        print(f"m={m} b={b} n={n}: max={opt} target={target} all={total}",
              "fillings by d:", by_d, "ear(1,3) star:", S == star, flush=True)
        family = tuple(sorted(A[i] for i in S))
        if family not in seen:
            seen.add(family)
            print("selected masks (decimal, grouped by d):",
                  {d: [a for a in family if degree[a] == d]
                   for d in sorted({degree[a] for a in family})}, flush=True)
```
