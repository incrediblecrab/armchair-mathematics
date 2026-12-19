```python
from collections import Counter
from itertools import combinations
from math import comb, gcd

n = 35
G = (1 << n) - 1
units = [a for a in range(n) if gcd(a, n) == 1]

# A surviving level needs binom(d,k) distinct intermediate translates.
# If neither step to an intermediate translate has distance 1 or 2,
# both k and d-k are >=3. Only (6,3) could then survive.
large = [(d, k) for d in range(1, 18) for k in range(3, d-2)
         if comb(d, k) <= n-2]
assert large == [(6, 3)]
m = comb(6, 3)
assert 2*m > n
# If D has >=20 shifts of distance 3, D+D is the entire group.
# Hence every shift has distance <=6 by the triangle inequality.
# But the sum of all 35 distances is exactly b*(35-b).
upper = 3*m + 6*(n-1-m)
assert upper == 144 < min(b*(n-b) for b in range(5, 26))
print("Only possible level without a distance-1 or distance-2 step:", large,
      "distance-sum upper bound:", upper, "required minimum:", 5*30)

def rot(x, s):
    return ((x << s) & G) | (x >> (n-s))

def neck(x):
    return min(rot(x, s) for s in range(n))

def points(x):
    return [j for j in range(n) if x >> j & 1]

# A unit maps any nonzero step to g=gcd(step,35).
# On each g-cycle, distance is half the number of binary transitions.
# Choose exactly 2 or 4 transitions in total, even on each cycle.
def low_distance_masks(g):
    h = n // g
    tables = []
    for j in range(g):
        tails = [sum(1 << (j+g*r) for r in range(q, h)) for q in range(h)]
        tab = [[], [], []]
        for e in range(3):
            for positions in combinations(range(h), 2*e):
                x = 0
                for q in positions:
                    x ^= tails[q]
                tab[e].extend((x, x ^ tails[0]))
        tables.append(tab)

    def visit(j, left, x):
        if j == g:
            if left == 0:
                yield x
            return
        for e in range(left+1):
            for y in tables[j][e]:
                yield from visit(j+1, left-e, x | y)

    for dist in (1, 2):
        total = 0
        for x in visit(0, dist, 0):
            assert (x & ~rot(x, g)).bit_count() == dist
            total += 1
            if 5 <= x.bit_count() <= 25:
                yield x
        ways = (g*comb(h, 2) if dist == 1 else
                g*comb(h, 4) + comb(g, 2)*comb(h, 2)**2)
        assert total == (1 << g)*ways
        print("normalized step, distance, labelled masks before weight filter:",
              g, dist, total, flush=True)

near = set()
for g in (1, 5, 7):
    near.update(neck(x) for x in low_distance_masks(g))

done = set()
classes = Counter()
pairs = Counter()
fail = Counter()
survivors = []
for x in sorted(near):
    if x in done:
        continue
    p = points(x)
    orbit = {neck(sum(1 << (a*j % n) for j in p)) for a in units}
    done.update(orbit)
    B = min(orbit)
    b = B.bit_count()
    classes[b] += 1
    C = G ^ B
    shifts = [rot(C, s) for s in range(n)]
    period = len(set(shifts))
    shifts = shifts[:period]
    ds = [(C & ~F).bit_count() for F in shifts]
    assert sum(ds)*(n//period) == b*(n-b)
    for t in range(1, 1 + period//2):
        E, d = shifts[t], ds[t]
        K, X = C & E, C & ~E
        levels = Counter((F & X).bit_count() for F in shifts
                         if not (K & ~F or F & ~(C | E)))
        assert levels[0] == levels[d] == 1
        pairs[b] += 1
        bad = tuple(k for k in range(1, d) if levels[k] >= comb(d, k))
        if bad:
            # Independent check: intermediate translates are exactly those
            # attaining triangle equality for the cyclic distance profile.
            assert levels == Counter(ds[(t-s) % period] for s in range(period)
                                     if ds[s] + ds[(t-s) % period] == d)
            fail[d, bad] += 1
            survivors.append((B, t))
assert near <= done
print("Explicitly screened low-distance affine classes, pairs:",
      sum(classes.values()), sum(pairs.values()))
print("By |B| (weight, classes, pairs):",
      [(b, classes[b], pairs[b]) for b in range(5, 26)])
print("Surviving pair counts by (d,bad levels):", sorted(fail.items()))
print("Surviving (B bitmask,t), first 100 of", len(survivors), ":", survivors[:100])
```
