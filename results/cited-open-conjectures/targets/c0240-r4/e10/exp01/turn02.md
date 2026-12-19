```python
from collections import Counter
from itertools import combinations_with_replacement
from math import comb

N = 25
FULL = (1 << N) - 1

def mask(xs):
    return sum(1 << x for x in xs)

def points(x):
    return [i for i in range(N) if x >> i & 1]

def rot(x, t):
    return ((x << t) & FULL) | (x >> (N - t))

def subholes(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y - 1) & x

# Independent total affine-class count by Burnside, using cycle lengths.
fixed_sum = 0
for a in range(1, N):
    if a % 5 == 0:
        continue
    for b in range(N):
        seen = set()
        dp = [1] + [0] * 9
        for i in range(N):
            if i in seen:
                continue
            j, length = i, 0
            while j not in seen:
                seen.add(j)
                length += 1
                j = (a * j + b) % N
            for k in range(9, length - 1, -1):
                dp[k] += dp[k - length]
        fixed_sum += dp[9]
assert fixed_sum % 500 == 0
print("all affine classes, low-overlap classes:", fixed_sum // 500,
      fixed_sum // 500 - 565)

rows = [mask(range(i, N, 5)) for i in range(5)]
hard_d = mask([0, 1, 5, 6, 10, 11, 15, 16, 20])
for d in [(1 << 9) - 1, hard_d]:
    blocks = [rot(d, t) for t in range(N)]
    witness = {}
    for t, block in enumerate(blocks):
        for x in subholes(block):
            witness[x] = witness.get(x, 0) | (1 << t)
    weight = Counter(witness.values())
    anchors = sorted({min(rot(q, t) for t in range(N))
                      for q in weight if q.bit_count() >= 3})
    pools = {}
    for p in anchors:
        pools[p] = sum(w for q, w in weight.items()
                       if q & p and q.bit_count() >= p.bit_count())
    hard = [p for p in anchors if pools[p] > 512]
    print("D:", points(d), "largest pool:", max(pools.values()),
          "largest pool not exceeding 512:",
          max(s for s in pools.values() if s <= 512),
          "hard anchors:", [points(p) for p in hard])
    assert len(hard) == (2 if d == hard_d else 0)

    for p in hard:
        m = p.bit_count()
        pool = {x for x, q in witness.items() if q & p and q.bit_count() >= m}
        i, = [j for j in range(5) if p & ~rows[j] == 0]
        left, right = rows[i], rows[(i + 1) % 5]
        core = {a | b for a in subholes(left) for b in subholes(right)
                if b.bit_count() <= 2}
        assert core <= pool and p in {witness[x] for x in core}
        maxima = sorted(left | b for b in subholes(right) if b.bit_count() == 2)
        assert core == {x for u in maxima for x in subholes(u)}
        for u, v in combinations_with_replacement(maxima, 2):
            assert any(((u | v) & ~block) == 0 for block in blocks)

        # Primal weighted clique: include every hole of each selected mask.
        selected = {witness[x] for x in core}
        assert all(q & r for q, r in combinations_with_replacement(selected, 2))
        primal = sum(weight[q] for q in selected)
        assert primal == len(core)

        # Dual bound: each unit of this matching forces one omitted hole.
        # The load on each mask may not exceed its weight.
        edges = Counter()
        extras = sorted(pool - core)
        a = left & -left
        for x in extras:
            assert x & ~right == 0 and x.bit_count() in (3, 4)
            y = a | (right ^ x)
            assert y in core and (x | y) == (a | right)
            assert not any(((x | y) & ~block) == 0 for block in blocks)
            q, r = witness[x], witness[y]
            assert not (q & r)
            edges[q, r] += 1
        load = Counter()
        for (q, r), units in edges.items():
            load[q] += units
            load[r] += units
        assert all(units <= weight[q] for q, units in load.items())
        upper = len(pool) - sum(edges.values())
        assert primal == upper == 512
        print("anchor:", points(p), "pool:", len(pool),
              "excluded holes by size:", sorted(Counter(x.bit_count() for x in extras).items()),
              "matching units:", sum(edges.values()), "exact anchored optimum:", primal,
              "maximal holes:", len(maxima),
              "pairwise unions checked incl. diagonals:", comb(len(maxima) + 1, 2))
```
