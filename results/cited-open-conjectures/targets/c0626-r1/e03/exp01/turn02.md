```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import reduce
from operator import xor
from math import comb

V = range(9)
add = [[3*((a//3 + b//3) % 3) + (a%3 + b%3) % 3 for b in V] for a in V]
neg = [3*((-a//3) % 3) + (-a%3) % 3 for a in V]
neg = [next(b for b in V if add[a][b] == 0) for a in V]
def total(xs):
    return reduce(lambda a, b: add[a][b], xs, 0)
def sums(B, k):
    return Counter(map(total, combinations(B, k)))

# Check both short ternary thresholds used for pairing and for peeling.
shift = [[sum(1 << add[g][j] for j in V if mask >> j & 1)
          for mask in range(512)] for g in V]
for size, k in [(10, 6), (9, 3)]:
    tested = bad = 0
    for B in combinations_with_replacement(V, size):
        d = [1] + [0]*k
        for g in B:
            for j in range(k, 0, -1):
                d[j] |= shift[g][d[j-1]]
        tested += 1
        bad += not (d[k] & 1)
    assert tested == comb(size+8, 8) and bad == 0
    print("ternary multiset length, required zero length, tested, failures:",
          size, k, tested, bad)

# Seven unpaired binary residues are 1,...,7. The seven zero-XOR
# four-sets are the rows of A[a,x] = parity(a & x).
A = [[(a & x).bit_count() % 2 for x in range(1,8)] for a in range(1,8)]
assert all(sum(row) == 4 for row in A)
# Over F3, A inverse = 2A + 2J. Check rather than assume invertibility.
inv = [[(2*A[x][a]+2) % 3 for a in range(7)] for x in range(7)]
assert all(sum(A[i][x]*inv[x][j] for x in range(7)) % 3 == int(i == j)
           for i in range(7) for j in range(7))
triples = [[Q for Q in combinations(range(1,8), 3) if reduce(xor, Q) == r]
           for r in range(8)]
assert all(triples)

# Turn 1 left exactly these two pair-multiset orbits. Enumerate all
# singleton configurations surviving every four-singleton/four-pair cut.
for B in [(0,0,0,0,0,1,1,3), (0,0,0,0,0,1,3,4)]:
    four = sums(B, 4)
    viable_plane_sums = [g for g in V if not four[neg[g]]]
    four_after_split = sums(B[1:], 4)  # distinguish one particular zero pair
    assert four.keys() == four_after_split.keys()
    endpoint_options = [(a, neg[a]) for a in V if a <= neg[a]]
    counts = Counter()
    configs = 0
    for P in product(viable_plane_sums, repeat=7):
        S = [0] + [total(v for a, v in enumerate(P) for _ in range(inv[x][a]))
                   for x in range(7)]
        assert all(total(S[x+1] for x in range(7) if A[a][x]) == P[a]
                   for a in range(7))
        configs += 1
        for r in range(8):
            T = [total(S[x] for x in Q) for Q in triples[r]]
            for endpoints in endpoint_options:
                # One of the two indexed endpoints, three singletons,
                # four of the seven other complete pairs: exactly 12.
                N = sum(four_after_split[neg[add[e][t]]]
                        for e in endpoints for t in T)
                counts[N] += 1
    print("B, allowed plane sums, singleton configurations, "
          "split-pair cases, min/max restricted indexed N12, failures:",
          B, viable_plane_sums, configs, sum(counts.values()),
          (min(counts), max(counts)), counts[0])
    assert counts[0] == 0

# Check sharpness using the unrestricted indexed group-ring coefficient.
# Coordinates below are directly in C2 x C6 x C6.
def coefficient(seq):
    d = [Counter() for _ in range(13)]
    d[0][(0,0,0)] = 1
    for a,b,c in seq:
        for j in range(12,0,-1):
            for (x,y,z), n in d[j-1].items():
                d[j][(x^a,(y+b)%6,(z+c)%6)] += n
    return d[12][(0,0,0)]
for zeros in (11,12):
    seq = [(0,0,0)]*zeros + [(1,0,0)] + [(0,1,0)]*5 + [(0,0,1)]*5
    print("sharpness: length, full indexed N12:", len(seq), coefficient(seq))
```
