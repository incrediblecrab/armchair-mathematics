```python
from collections import Counter
from fractions import Fraction
from itertools import combinations

def parts(n, total, cap):
    if n == 0:
        if total == 0:
            yield ()
        return
    for x in range(min(cap, total-n+1), (total+n-1)//n-1, -1):
        for rest in parts(n-1, total-x, x):
            yield (x,) + rest

patterns = []
for m in parts(13, 85, 8):
    H, P = sum(x >= 6 for x in m), sum(x//3 for x in m)
    if m[0] == 8 and P <= 22:
        patterns.append((m, H, P))
assert len(patterns) == 141
print("Cannot reserve ten heavy labels, by heavy count:",
      sorted(Counter(H for _, H, _ in patterns if H < 10).items()))
print("Can reserve ten iff heavy affine rank is five, by (heavy, packets):",
      sorted(Counter((H,P) for _,H,P in patterns if H >= 10).items()))

# Count ordered heavy projections exactly, fixing the first at zero.
# Repetitions are permitted: distinct original labels may project equally.
for H in (10, 11):
    ranks = Counter({0: 1})
    for _ in range(H-1):
        nxt = Counter()
        for h, n in ranks.items():
            nxt[h] += n * 3**h
            if h < 5:
                nxt[h+1] += n * (243 - 3**h)
        ranks = nxt
    assert sum(ranks.values()) == 243**(H-1)
    print("H, full-span placements, fraction deficient:", H, ranks[5],
          Fraction(sum(ranks.values())-ranks[5], sum(ranks.values())))

# Apply the SAME 25-term ternary lemma to a mixed rank-four reserve:
# 16 packets from eight heavies span the translated hyperplane using eight;
# choose four more packets whose indexed two-sums cover the quotient C3.
def two_counts(residues):
    return tuple(sum((x+y)%3 == t for x,y in combinations(residues,2))
                 for t in range(3))

print("two-sum counts for 2 inside + 2 outside:",
      {tuple(v): two_counts(v) for v in [(0,0,1,1),(0,0,1,2),(0,0,2,2)]})

def rank4_status(H, P, plus, minus):
    inside = P-plus-minus
    assert inside >= 2*H and H >= 10
    if inside >= 22:
        return "flat"
    available = [0]*(inside-16) + [1]*plus + [2]*minus
    if any(all(two_counts(v)) for v in combinations(available,4)):
        return "mixed reserve"
    return "neither"

all_placements_closed = Counter()
for H,P in sorted({(H,P) for _,H,P in patterns if H >= 10}):
    n = sum((h,p) == (H,P) for _,h,p in patterns)
    by_out = {}
    for outside in range(P-2*H+1):
        statuses = {rank4_status(H,P,i,outside-i) for i in range(outside+1)}
        assert len(statuses) == 1
        by_out[outside] = statuses.pop()
    # Ranks <=3 already meet the flat threshold using just the heavy packets.
    assert all(2*H >= 14+2*h and H >= 2*h for h in range(4))
    if "neither" not in by_out.values():
        all_placements_closed[H,P] = n
    print("(H,P), #patterns, rank-4 status by outside packet count:",
          (H,P), n, by_out)
print("newly closed for every placement:", dict(all_placements_closed),
      "total", sum(all_placements_closed.values()))
```
