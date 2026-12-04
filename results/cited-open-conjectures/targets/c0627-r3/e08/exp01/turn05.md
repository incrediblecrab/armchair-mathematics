```python
from itertools import combinations
from functools import reduce
from operator import xor
from collections import Counter

# Four-free lifts not already excluded by the 18-pair packing.
# In the rank-deficient cases, translate the original sequence so that
# the m distinct divided labels lie in their direction space H.
# A usable leftover block sums to zero in G' = C4^c x C2^(6-c),
# c=codim H. Mark length in C2. Deleting zero sums until the
# remainder is zero-sum-free leaves at most D(G' x C2)-1 = 7+2c
# terms. The union of the deleted blocks is even and usable.
for m, d, good in [(12, 4, range(10, 23, 2)), (13, 5, range(10, 21, 2))]:
    n, c = 46-2*m, 6-d
    lengths = [j for j in range(0, n+1, 2) if n-j <= 7+2*c]
    assert set(lengths) <= set(good)
    print("pairs", m, "rank", d, "long usable block lengths", lengths)

# m=12, d=5: layers for 5 and 7 whole pairs are full (turn 4).
# It suffices to find a usable block of 14 or 16 in 22 distinct
# leftover parities. Split on the one mod-4 coordinate of G'.
# If >=20 parities lie on one side, take 20 of them. After translating
# into the even-coordinate subgroup these lift to 20 distinct binary
# six-vectors. The 4-layer is full in their direction space (turn 4:
# the worst rank-5/6 maxima are 12/18). It contains their total;
# the complementary 16 sum to zero. Translation preserves 16-sums.
#
# Otherwise find a crossing parallelogram deleting which preserves
# affine span. It gives two parallel pairs of direction v, v_first=1.
# One relative orientation has an even double switch nonzero in the
# mod-4 coordinate. Set parity using 12 of the other 18 terms, then
# perform the switch if needed: total length 14. The 12-layer on 18
# distinct points is full in the direction space by the independent
# matching argument of turn 4 (complement length 6).
#
# Three terms on the small side: 3*19>32 crossing pairs, so some
# direction repeats; after deletion, 17 big-side points span that
# hyperplane and one small-side point remains. Otherwise reserve an
# affine frame extending a frame of the big side, then pigeonhole
# crossing directions among the unreserved terms.
for a in range(3, 12):
    b = 22-a
    checks = []
    for D in range(1, 7):  # affine dimension of all leftover parities
        for e in range(D):  # affine dimension of the big side
            if b > 2**e or a > 2**(D-1) or D-e > a:
                continue
            if a == 3:
                assert a*b > 2**(D-1) and b-2 > 2**(D-2) and a-2 >= 1
                checks.append((D, e, a*b, 2**(D-1)))
            else:
                cross = (a-(D-e)) * (b-(e+1))
                assert cross > 2**(D-1)
                checks.append((D, e, cross, 2**(D-1)))
    print("small side", a, "crossing certificate (rank,big rank,pairs,directions)", checks)

# m=12, d=6: enumerate EVERY normalized 12-label set with a hole
# in its 6-layer. All other sets absorb the carry of a parity-zero
# 16-subset of the 22 leftovers (Sidorenko). Normalize a frame to
# 0,e_1,...,e_6 and permute it to normalize the missing target.
# A target's unique even frame representation has size 0,2,4 or 6.
def sx(xs):
    return reduce(xor, xs, 0)
def mask(xs):
    return reduce(int.__or__, (1 << x for x in xs), 0)

allbits = (1 << 64)-1
low = [mask(x for x in range(64) if not x & (1 << i)) for i in range(6)]
def shift(a, v):
    while v:
        k = v & -v
        w = low[k.bit_length()-1]
        a = ((a & w) << k) | ((a >> k) & w)
        v -= k
    return a

seed = (0,1,2,4,8,16,32)
initial = tuple(mask(sx(a) for a in combinations(seed,j)) for j in range(7))
hist = Counter()
examples = {}
for size in (0,2,4,6):
    t = (1 << (size-1))-1 if size else 0
    if initial[6] & (1 << t):
        print("target frame weight",size,"already hit")
        continue
    nodes = [0]
    def visit(B, avail, layers):
        nodes[0] += 1
        if len(B) == 12:
            assert not (layers[6] >> t) & 1
            key = tuple(64-layers[j].bit_count() for j in range(2,7))
            hist[key] += 1
            examples.setdefault(key, (B,t))
            return
        while len(B)+avail.bit_count() >= 12:
            bit = avail & -avail
            avail -= bit
            x = bit.bit_length()-1
            rest = avail & ~shift(layers[4], x^t)
            if len(B)+1+rest.bit_count() >= 12:
                new = (1,) + tuple(layers[j] | shift(layers[j-1], x) for j in range(1,7))
                visit(B+(x,),rest,new)
    visit(seed, allbits & ~mask(seed) & ~shift(initial[5],t), initial)
    print("target frame weight",size,"nodes",nodes[0])
print("normalized marked exceptions by #holes in layers 2..6",sorted(hist.items()))
print("not settled by a full layer at leftover length 8,10,12,14 or 16:",
      sum(v for key,v in hist.items() if min(key)>0))
print("first examples", list(examples.items())[:12])
```
