```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb

# Order coordinates as (short label, long residue); 100 is integer 4.
grid = [(s, a) for a in range(1, 7) for s in range(4) if (s, a) != (0, 4)]
pairs = [(grid.index((s, a)), grid.index((s ^ 1, a)))
         for a in range(1, 7) for s in (0, 2)
         if (s, a) in grid and (s ^ 1, a) in grid]
assert len(grid) == 23 and len({i for p in pairs for i in p}) == 22

# A union of six pairs has short sum 0. Pair i has even long sum 2*b_i,
# where b_i = a_i XOR u_left XOR u_right. Thus this 12-mask hits iff
# its six b_i XOR to zero. Disjointness leaves the b_i unrestricted.
restricted = [sum((1 << i) | (1 << j) for i, j in six)
              for six in combinations(pairs, 6)]
assert len(set(restricted)) == comb(11, 6) == 462
assert all(m.bit_count() == 12 for m in restricted)

def count_xor(seq, k, dim):
    size = 1 << dim
    f = [[0] * size for _ in range(k + 1)]
    f[0][0] = 1
    for i, b in enumerate(seq):
        for h in range(min(i + 1, k), 0, -1):
            prev, cur = f[h - 1], f[h]
            for x, v in enumerate(prev):
                cur[x ^ b] += v
    return f[k][0]

hist = Counter()
first = {}
for bs in combinations_with_replacement(range(8), 11):
    n = count_xor(bs, 6, 3)
    hist[n] += 1
    first.setdefault(n, bs)
assert sum(hist.values()) == comb(18, 7)
print("quotient-zero masks by size:",
      {k: count_xor([8*s + a for s, a in grid], k, 5) for k in (4, 12)})
print("six-pair mask count:", len(restricted), "pair-sum profiles:", sum(hist.values()))
print("zero-hit profiles:", hist[0], "min/max indexed hits on restricted masks:",
      min(hist), max(hist), "profiles attaining minimum:", hist[min(hist)])

# Realize a minimizing profile and cross-check the restricted count using
# actual coordinatewise sums in C4^3 + C2^2, not the pair-sum criterion.
bs = first[min(hist)]
u = [0] * len(grid)
for (i, j), b in zip(pairs, bs):
    u[j] = grid[i][1] ^ b
lift = [tuple(((a >> t) & 1) + 2*((v >> t) & 1) for t in range(3)) +
        (s & 1, s >> 1) for (s, a), v in zip(grid, u)]
mod = (4, 4, 4, 2, 2)
direct = sum(all(sum(g[t] for i, g in enumerate(lift) if m >> i & 1) % d == 0
                 for t, d in enumerate(mod)) for m in restricted)
assert direct == min(hist)
print("minimizing pair sums:", bs, "direct indexed restricted count:", direct)
```
