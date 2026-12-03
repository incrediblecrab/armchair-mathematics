```python
from itertools import combinations, permutations
from collections import Counter
from math import factorial
from time import monotonic

# Exhaust the unrestricted branch with two rows at folded distance one.
# Normalize their exceptional column to + in every row. On the other
# ten columns the two rows are 0 and 1023. For any other row-pair
# difference d, take the cut whose side omitting the exceptional column
# is supp(d). Both the special pair and this pair collide there, so no
# other difference can be contained in d. Thus the 77 differences other
# than 1023 form an antichain, with no repeats.
#
# Using supp(d) and its complement in the ten columns as the side
# omitting the exceptional column shows that both projections of ALL
# rows on the other side have at most one collision. Hence 4<=|d|<=6.
# For any outer row y, both y and ~y occur as differences. Two other
# outer rows cannot agree OR disagree throughout y (or throughout ~y):
# that would give comparable differences. Thus on each half the ten
# other outer rows need ten distinct sign classes, forcing |y|=5.
#
# Fix one outer row with ones on A={0,...,4} and zeros on B={5,...,9}.
# All other outer rows have intersection size 2 or 3 with A, by the
# distance bound and parity. Orient their ten-bit words to have exactly
# two ones on A. The ten traces on A must be distinct, as must the
# ten pairs of zeros on B. So the unoriented configuration is specified
# by a bijection f:E(K5)->E(K5). This orientation is for enumeration
# only: both physical ten-bit words will be tested if necessary.

t0 = monotonic()
E = [sum(1 << i for i in p) for p in combinations(range(5), 2)]
ix = {v:i for i,v in enumerate(E)}
aut = [tuple(ix[sum(1 << pi[i] for i in range(5) if e >> i & 1)]
             for e in E) for pi in permutations(range(5))]
assert len(set(aut)) == 120
# Quotient permutations of the B coordinates by taking the smallest
# representative of the ordered first three images; stabilizers trivial
# or nontrivial are both handled by multiplying by the orbit size.
orbits = {}
for p in permutations(range(10), 3):
    key = min(tuple(g[i] for i in p) for g in aut)
    orbits[key] = orbits.get(key, 0) + 1
assert sum(orbits.values()) == 720

tot = Counter()
first_shape = None
witness = None
A = 31
ALL = 1023

def min_hist(rows):
    h = Counter()
    for s in range(0, 2048, 2):
        def coll(mask):
            b = Counter(min(x & mask, (~x) & mask) for x in rows)
            return sum(n*(n-1)//2 for n in b.values())
        h[min(coll(s), coll(2047 ^ s))] += 1
    return h

def valid_traces(outer):
    for w in outer:
        for s in (w, ALL ^ w):
            if len({min(x & s, (~x) & s) for x in outer if x != w}) != 10:
                return False
    return True

for prefix, weight in orbits.items():
    rest = sorted(set(range(10)) - set(prefix))
    for tail in permutations(rest):
        f = prefix + tail
        tot["bijections"] += weight
        # The two normalized words intersect in
        # 1+|e_i & e_j|+|e_f(i) & e_f(j)|. It cannot be just one.
        if any(not (E[i] & E[j] or E[f[i]] & E[f[j]])
               for i in range(10) for j in range(i)):
            continue
        tot["pair_distance_ok"] += weight
        outer = [A] + [e | ((31 ^ E[g]) << 5) for e,g in zip(E,f)]
        if not valid_traces(outer):
            continue
        tot["all_trace_constraints_ok"] += weight
        if first_shape is None:
            first_shape = f
        # Flipping all ten-bit words swaps the special rows. Fix A's
        # orientation and enumerate all remaining choices independently.
        for sig in range(1024):
            words = [0, ALL, A] + [y ^ (ALL if sig >> i & 1 else 0)
                                   for i,y in enumerate(outer[1:])]
            ds = [x ^ y for x,y in combinations(words,2) if (x ^ y) != ALL]
            if len(set(ds)) != 77:
                continue
            if any(d != e and d & e == d for d in ds for e in ds):
                continue
            tot["oriented_antichains"] += weight
            rows = [w << 1 for w in words]
            h = min_hist(rows)
            if max(h) <= 1:
                witness = (rows, h)
                break
        if witness:
            break
    if witness:
        break
print("distance-one branch, labeled multiplicities:", sorted(tot.items()))
print("prefix orbit sizes:", sorted(Counter(orbits.values()).items()))
print("first unoriented trace survivor:", first_shape, "seconds:", round(monotonic()-t0,2))
if witness:
    print("SIGN WITNESS and independent histogram:", witness)
else:
    assert tot["bijections"] == factorial(10)
    print("No distance-one sign witness; this does not exclude the eleven-column tier.")
```
