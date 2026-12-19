```python
from itertools import combinations, permutations, product
from functools import cache
from math import comb

edges = list(combinations(range(4), 2))  # 01,02,03,12,13,23
perms = [tuple(edges.index(tuple(sorted((p[u], p[v])))) for u, v in edges)
         for p in permutations(range(4))]
images = {}
canonical = {}
for x in product(range(3), repeat=6):
    if x not in canonical:
        orbit = sorted({tuple(x[i] for i in p) for p in perms})
        assert x == orbit[0]
        images[x] = orbit
        canonical.update((y, x) for y in orbit)
profiles = sorted(images)
assert len(profiles) == 66 and len(canonical) == 729

# Orbit ID = 4 * lexicographic profile index + a_bit + 2*b_bit.
idx = {x: i for i, x in enumerate(profiles)}
N, FULL = 264, (1 << 14) - 1
weight = [len(images[x]) * 2**x.count(1) for x in profiles for z in range(4)]
seed = 4 * idx[canonical[(2, 2, 2, 0, 0, 0)]] + 1
assert weight[seed] == 4

# Compute both minima over all relative vertex permutations. Independent
# copy swaps attain the blockwise minimum in each doubled edge.
edge_min = {}
for x in profiles:
    for y in profiles:
        sums = [tuple(a+b for a, b in zip(x, t)) for t in images[y]]
        edge_min[x, y] = (
            min(sum(max(0, s-2) for s in row) for row in sums),
            min(sum(max(0, 2-s) for s in row) for row in sums))

def minima(i, j):
    h, k = edge_min[profiles[i//4], profiles[j//4]]
    return h + (i & j & 3).bit_count(), k + (~(i | j) & 3).bit_count()

# Independent verification on 14-bit masks: transitivity lets us fix the
# first mask in each orbit, but the second ranges over every member.
groups = [[] for _ in range(N)]
for m in range(1 << 14):
    x = tuple(((m >> (2*k)) & 3).bit_count() for k in range(6))
    groups[4 * idx[canonical[x]] + (m >> 12)].append(m)
assert list(map(len, groups)) == weight and sum(weight) == 1 << 14
for i, group in enumerate(groups):
    m = group[0]
    for j, other in enumerate(groups):
        direct = (min((m & t).bit_count() for t in other),
                  min((FULL ^ (m | t)).bit_count() for t in other))
        assert direct == minima(i, j)

def katona_count(m):
    d = m - m % 2
    return (1 << (m-d)) * sum(comb(d, j) for j in range((d-2)//2 + 1))

products = [katona_count(m)*katona_count(14-m) for m in range(2, 8)]
M = max(products)
assert M == 2046
viable = [i for i in range(N) if min(minima(i, i)) >= 2]
eligible = [i for i in viable if min(minima(i, seed)) >= 2]
assert seed in eligible
bad = {i: sum(1 << j for j in eligible if j != i and min(minima(i, j)) < 2)
       for i in eligible}
print("product sizes for smaller blocks 2..7:", products)
print("seed ID, self-compatible orbits, seed-compatible survivors, survivor weight, conflict edges:",
      seed, len(viable), len(eligible), sum(weight[i] for i in eligible),
      sum(s.bit_count() for s in bad.values())//2, flush=True)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

# Exact independent-set recurrence. Components add; otherwise partition
# all solutions according to whether they contain the branching vertex.
@cache
def solve(s):
    if not s:
        return 0, 0, 1  # maximum weight, one attaining mask, number of maximizers
    component = frontier = s & -s
    while frontier:
        nxt = 0
        for i in bits(frontier):
            nxt |= bad[i]
        frontier = nxt & s & ~component
        component |= frontier
    if component != s:
        a, x, r = solve(component)
        b, y, t = solve(s ^ component)
        return a+b, x|y, r*t
    v = max(bits(s), key=lambda i: ((bad[i] & s).bit_count(), weight[i], -i))
    bit = 1 << v
    rest = s ^ bit
    a, x, r = solve(rest)
    b, y, t = solve(rest & ~bad[v])
    b += weight[v]
    if b > a:
        return b, y|bit, t
    return a, x, r + (t if a == b else 0)

value, chosen, count = solve(sum(1 << i for i in eligible if i != seed))
value += weight[seed]
ids = list(bits(chosen | (1 << seed)))
family = sorted(m for i in ids for m in groups[i])
assert value == len(family) == sum(weight[i] for i in ids)
assert set(groups[seed]) <= set(family)
pair_min = (min((m & t).bit_count() for m in family for t in family),
            min((FULL ^ (m | t)).bit_count() for m in family for t in family))
assert min(pair_min) >= 2
print("exact seeded maximum, deficit M-max, number of maximizing orbit lists, DP states:",
      value, M-value, count, solve.cache_info().currsize)
print("attaining orbit IDs:", ids)
print("attaining profiles (six edge occupancies : ab-mask : weight):",
      " ".join("".join(map(str, profiles[i//4])) + f":{i%4}:{weight[i]}" for i in ids))
print("expanded family min intersection, min common omissions:", pair_min)
```
