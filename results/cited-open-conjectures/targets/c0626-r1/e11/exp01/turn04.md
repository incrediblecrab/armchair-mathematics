```python
from itertools import product, combinations_with_replacement
from collections import Counter

def allocations(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for tail in allocations(n - i, k - 1):
                yield (i,) + tail

V = range(9)
add = [[(a % 3 + b % 3) % 3 + 3 * ((a // 3 + b // 3) % 3)
        for b in V] for a in V]
neg = [next(b for b in V if add[a][b] == 0) for a in V]
triples = [tuple(t.count(i) for i in V)
           for t in combinations_with_replacement(V, 3)
           if add[add[t[0]][t[1]]][t[2]] == 0]

# Base of inverse Kemnitz, including the one-tag rigidity needed to lift it.
ext = set()
for length in (8, 9):
    tested = survivors = 0
    for h in allocations(length, 9):
        tested += 1
        if not any(all(v <= n for v, n in zip(t, h)) for t in triples):
            survivors += 1
            if length == 8:
                ext.add(h)
                assert sorted(filter(None, h)) == [2] * 4
    print("C3^2 exact triple avoidance:", length, tested, survivors)
    assert survivors == (54 if length == 8 else 0)
changes = 0
for h in ext:
    for x, y in product(V, repeat=2):
        if x != y and h[x]:
            g = list(h)
            g[x] -= 1
            g[y] += 1
            changes += tuple(g) in ext
assert changes == 0
print("distinct one-tag changes preserving eight-tag extremality:", changes)

for r in (3, 9, 27):
    # One-block exchange, assuming inverse Kemnitz at modulus r:
    # residual R has four sites with r-1 copies each. Restoring Z of length
    # r cannot permit two disjoint r-zeros. After removing any r-zero the
    # remainder must therefore have four sites of multiplicity r-1 again.
    parts = list(allocations(r - 1, 4))
    # If Z contains a term x at an old site, remove x and the r-1 old copies.
    # Three untouched sites persist, leaving only one possible additional site.
    insider = [v for v in parts
               if all(t in (0, r - 1) for t in
                      (r-1+v[0], r-1+v[1], r-1+v[2], v[3]))]
    assert insider == [(0, 0, 0, r-1)]
    # Z=x y^(r-1); its sum is x-y, so even this case forces x=y.
    assert (-(r - 1)) % r == 1
    # If all of Z is outside, take z in Z. Kemnitz on R+z supplies z plus
    # r-1 old terms. A pure draw would force z equal to that old site.
    # Every mixed draw leaves all four old sites AND the remaining outsiders.
    pure = mixed = 0
    for v in parts:
        if max(v) == r-1:
            pure += 1
        else:
            assert all(r-1-n > 0 for n in v) and r-1 > 0
            mixed += 1
    print("one-block exchange r =", r, "insider allocations:", insider,
          "outsider draws pure/mixed:", (pure, mixed))

    # Self-contained induction for the inverse theorem at 3r. From length
    # 12r-4 extract eight r-zeros modulo r. Nine would contain a triple
    # of kernel tags summing to zero, so the residual is extremal. By the
    # exchange just checked all eight blocks are homogeneous modulo r.
    # Their eight kernel tags are extremal in C3^2. Swapping any endpoint
    # with a residual term at the same site cannot change just one tag.
    # Hence each site having a block is constant upstairs, and cannot have
    # 3r copies. Sites without a block already have just r-1 terms.
    assert 12*r-4-7*r >= 4*r-3 and 12*r-4-8*r == 4*r-4
    cases = [v for v in allocations(8, 4)
             if all((e+1)*r-1 < 3*r for e in v)]
    assert cases == [(2, 2, 2, 2)]
    print("inverse induction modulus", 3*r, "restored eight-block allocations:", cases)

    # In the target problem exactly five r-blocks are restored instead.
    m = 3*r
    assert 3*m-4-5*r == 4*r-4
    counts = Counter(tuple(sorted(((e+1)*r-1 for e in v), reverse=True))
                     for v in allocations(5, 4)
                     if all((e+1)*r-1 < m for e in v))
    print("five-block allocations at m =", m, dict(counts))

# Exact indexed check of the induction bridge for EVERY possible system
# of kernel tags: six blocks of weight 1, last block of weight 1 or 2.
for w in (1, 2):
    stats = Counter()
    best = None
    for h in combinations_with_replacement(V, 6):
        dp = [[0]*9 for _ in range(7)]
        dp[0][0] = 1
        for i, a in enumerate(h):
            for k in range(i, -1, -1):
                for b in V:
                    dp[k+1][add[a][b]] += dp[k][b]
        for z in V:
            n3 = dp[3][0] + dp[3-w][neg[z]]
            n6 = dp[6][0] + dp[6-w][neg[z]]
            stats[(n3 > 0, n6 > 0)] += 1
            best = n3+n6 if best is None else min(best, n3+n6)
    assert best > 0
    print("bridge final weight", w, "tag profiles", sum(stats.values()),
          "presence (3,6):", dict(stats), "minimum indexed unions", best)
```
