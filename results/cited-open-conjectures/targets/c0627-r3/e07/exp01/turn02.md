```python
from itertools import combinations
from collections import Counter
from math import comb

# Improve the greedy packing on the distinct leftover parities. If a
# maximum packing leaves a cap R, then for every packed plane Q, R+Q
# cannot be repacked into two planes. Classify this obstruction exactly.
V = range(64)
def mask(xs):
    return sum(1 << x for x in xs)
def points(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b
def planes_in(xs):
    xs = sorted(xs)
    avail = set(xs)
    return [mask((a,b,c,a^b^c)) for a,b,c in combinations(xs,3)
            if a^b^c > c and a^b^c in avail]
planes = planes_in(V)
assert len(planes) == 10416

# Normalize an affine basis of each cap. The remaining points are
# enumerated, rather than assuming a classification of small caps.
def cap_types(n):
    types = {}
    for dim in range(2,7):
        if dim + 1 > n or comb(n,2) > 2**dim - 1:
            continue
        frame = [0] + [1 << i for i in range(dim)]
        other = sorted(set(range(1 << dim)) - set(frame))
        for extra in combinations(other,n-len(frame)):
            R = frame + list(extra)
            if len({a^b for a,b in combinations(R,2)}) != comb(n,2):
                continue
            # At sizes 6 and 8 all surviving frames have at most one
            # extra point. The size of its unique even affine circuit
            # classifies a one-dependence configuration up to affinity.
            assert len(extra) <= 1
            dep = 0 if not extra else 2*((extra[0].bit_count()+2)//2)
            types.setdefault((dim,dep),R)
    return types

for n in (6,8):
    for typ,R in cap_types(n).items():
        rm = mask(R)
        bad = []
        repair_counts = Counter()
        for Q in planes:
            if Q & rm:
                continue
            local = planes_in(R + list(points(Q)))
            repairs = sum(not (a & b) for a,b in combinations(local,2))
            repair_counts[repairs] += 1
            if repairs == 0:
                bad.append(Q)
        totals = Counter(x for Q in bad for x in points(Q))
        print("residual",n,"(affine dimension,circuit size)",typ,"R",R,
              "bad outside planes",len(bad),"union size",len(totals),
              "point degree histogram",dict(sorted(Counter(totals.values()).items())),
              "two-plane repack counts",dict(sorted(repair_counts.items())),
              flush=True)

# Independent repacking: two terms whose parities differ by d form
# an offset pair of sum d+2b (d is represented by 0/1 coordinates).
# Among h such pairs, four labels XORing to zero give an 8-term zero.
# For extra parity-zero quartets of sums 2c use labels c^d: whenever
# i+2j is 4,12,20, i is even and i//2 equals j mod 2.
for m in range(11,-1,-1):
    n = 42-2*m
    h = (comb(n,2)+62)//63
    # h disjoint offset pairs in the squarefree residual, leaving the
    # m original equal-parity pairs intact. Two of those make a plane
    # block even if their parity sites coincide.
    b = m//2 + max(0,(n-2*h-8+3)//4)
    reason = ("12 offset pairs" if h>=12 else
              "11 offset pairs + 2 quartets" if h==11 and b>=2 else
              "10 offset pairs + 4 quartets" if h==10 and b>=4 else "-")
    print("original pairs",m,"distinct residual",n,
          "forced offset pairs",h,"outside quartets",b,"exclusion",reason)
```
