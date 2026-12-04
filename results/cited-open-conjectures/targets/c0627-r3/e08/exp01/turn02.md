```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import reduce
from operator import xor
from math import comb

# Lift-feasibility test for the profiles that provably lack the packing.
# In a four-free lift, m disjoint equal-parity pairs give m DISTINCT
# divided sums in F_2^6. Fourteen such labels of XOR zero give 28 terms.
# For 19 labels B, translate by XOR(B). Their new total is zero and
# translation preserves every 14-sum. We now need a 5-subset of XOR zero.
#
# The translated 19-set has an odd dependency (the whole set). A shortest
# odd dependency is a circuit: deleting a proper even dependency would
# shorten it. If there is no 5-sum, its size is 1, 3 or 7. Normalize all
# but one circuit point to basis vectors and extend to a basis of span(B).
# Exhaustively maximize the size of a 5-zero-free extension of each seed.

def sx(a):
    return reduce(xor, a, 0)

def max_extension(d, circuit):
    seed = tuple([1 << i for i in range(d)] + [(1 << (circuit - 1)) - 1])
    layers = tuple({sx(a) for a in combinations(seed, j)} for j in range(1, 5))
    assert len(set(seed)) == len(seed) and not any(sx(a) == 0 for a in combinations(seed, 5))
    pool = sorted(set(range(1 << d)) - set(seed) - layers[3])
    best = seed
    nodes = 0

    def visit(chosen, available, sums):
        nonlocal best, nodes
        nodes += 1
        if len(chosen) > len(best):
            best = chosen
        s1, s2, s3, s4 = sums
        for i, x in enumerate(available):
            if len(chosen) + len(available) - i <= len(best):
                break
            # Every new forbidden fifth point completes x and an old triple.
            forbidden = {x ^ y for y in s3}
            rest = [y for y in available[i+1:] if y not in forbidden]
            if len(chosen) + 1 + len(rest) <= len(best):
                continue
            visit(chosen + (x,), rest,
                  (s1 | {x}, s2 | {x ^ y for y in s1},
                   s3 | {x ^ y for y in s2}, s4 | forbidden))

    visit(seed, pool, layers)
    assert all(sx(a) != 0 for a in combinations(best, 5))
    return len(best), nodes, best

maxima = []
for d in (5, 6):  # 19 distinct labels cannot have smaller linear rank
    for c in (1, 3, 7):
        if c - 1 <= d:
            n, nodes, witness = max_extension(d, c)
            maxima.append(n)
            print("rank", d, "circuit seed", c, "exact maximum", n,
                  "nodes", nodes, "extremizer", witness)

def cost(n):
    return 0 if n == 1 else 1 + comb(max(1, n-2), 2)

def frame(m):
    return min(m) >= 3 and sum(m) >= 36 and sum((x-3)//2 for x in m) >= 5

hard = Counter()
for p in combinations_with_replacement(range(1, 12), 8):
    if sum(p) != 46 or sum(map(cost, p)) > 64:
        continue
    for c in (4, 6, 8):
        for a in set(combinations(p, c)):
            b = tuple(sorted((Counter(p) - Counter(a)).elements()))
            if any(frame(a[:i] + a[i+1:] + b) for i in range(c)):
                continue
            assert b and min(b) < 3
            hard[c, sum(x//2 for x in p)] += 1

print("no-packing orbits by (circuit size, disjoint equal-parity pairs)", sorted(hard.items()))
if max(maxima) < 19:
    print("Every four-free lift with >=19 equal-parity pairs has N28>0.")
    print("No-packing orbits excluded for EVERY four-free lift:",
          sum(v for (_, m), v in hard.items() if m >= 19), "of", sum(hard.values()))
    print("At length 46 this lift test applies whenever <=8 parity sites have odd multiplicity.")
else:
    print("Size alone did not settle the normalized label search; total XOR must also be tested.")
```
