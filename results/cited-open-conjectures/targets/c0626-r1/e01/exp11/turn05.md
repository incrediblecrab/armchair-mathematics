```python
from itertools import product
from collections import Counter

def comps(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for tail in comps(n - i, k - 1):
                yield (i,) + tail

def tag_sizes(m):
    return {sum(y) for y in product(*(range(n + 1) for n in m))
            if (y[1] + y[3]) % 4 == 0 and (y[2] + y[3]) % 2 == 0}

# Nine tags suffice to peel a zero-tag quartet; certify this directly.
assert all(4 in tag_sizes(m) for m in comps(9, 4))

# C = sum floor(b_i/q) for the six untagged types. C>=5 finishes.
# Otherwise write their remainder deficits from q-1 as A (zero),
# four deficits with sum E (ordinary basis), and D (last basis).
# V=A+E+D. The fiber length is (4-C)q+5+V.
# If V>=q, peel (5-C)q terms in quartets, then use C untagged q-blocks.
# If V<q, peel (4-C)q+4B terms, B=floor(V/4), leaving m of size 5+v,
# v=V%4. Reserve four zero-sum q-blocks, leaving B usable quartets.
#
# A size y=s+4j, s in tag_sizes(m), 0<=j<=B, 1<=y<=q, suffices if
# the representatives 5y,-y,-y,-y,-y,-2y mod q fit the residual caps.
# Their sum plus y is q*(4+ceil(2y/q)-floor(5y/q)), between q and 5q.
# Thus the reserve can pad to exactly 5q.
#
# For class c mod 4, the number of forbidden y in [1,q] is at most
# H + extra, H=A//4+E//4+2*(D//8): the three failure tests are
# (-5y mod q) in [1,A], y in [1,E], and (2y mod q) in [1,D].
# The first map permutes residues; in a fixed class the third is
# two-to-one onto its class mod 8. If H<B, the B positive attainable
# multiples of four already suffice. Otherwise H=B and the remainders
# Ar=A%4, Er=E%4, Dr=D%8 sum to v<=3.
def extra(c, Ar, Er, Dr):
    return (int(0 < (-5*c) % 4 <= Ar) + int(0 < c <= Er)
            + 2*int(0 < 2*c <= Dr))

profiles = [(v, m, tag_sizes(m)) for v in range(4) for m in comps(5+v, 4)]
tally = Counter()
exceptions = Counter()
unresolved = []

for v, m, S in profiles:
    for Ar, Er, Dr in comps(v, 3):
        F = [extra(c, Ar, Er, Dr) for c in range(4)]

        # B=0: no clipping since q>=8 and s<=8.
        assert any(sum(s > 0 and s % 4 == c for s in S) > F[c]
                   for c in range(4))
        tally["B=0: direct count"] += 1

        # B>=1: within one residue class, [s,s+4B] in steps of four
        # merge, even if consecutive starts differ by eight. q-4B is
        # either 4 or >=8; all gaps >=8 have identical unclipped ends.
        for gap in (4, 8):
            intervals = {}
            for c in range(4):
                starts = [s for s in S if s % 4 == c]
                if not starts:
                    continue
                lo = min(starts) or 4  # remove y=0
                end = min(max(starts), gap - (gap-c) % 4)
                intervals[c] = (lo, end)  # inclusive upper end is 4B+end
            if any(1+(end-lo)//4 > F[c] for c,(lo,end) in intervals.items()):
                tally[f"B>=1, gap {gap}: direct count"] += 1
                continue

            # In the exceptional clipped profiles a nonzero class contains
            # every point except c itself and has at most B forbidden points.
            # Failure on the attainable points would therefore force c good.
            holes = [c for c in (1,2,3)
                     if gap == 4 and F[c] == 0 and intervals.get(c) == (c+4,c)]
            if not holes:
                unresolved.append((m, (Ar,Er,Dr), gap, intervals))
                continue
            c = holes[0]
            exceptions[(v,Ar,Er,Dr,c)] += 1
            # If c is good, E<c and D<2c, hence E=Er, D=Dr and
            # A=4B+Ar=q-4+Ar. For q>=16, 5c mod q = 5c, too large.
            assert 5*c < 16 and 5*c > 3-Ar
            tally["B>=1, gap 4: unique-hole argument for q>=16"] += 1

print("Residual tag profiles:", len(profiles))
print("Symbolic cases:", dict(tally))
print("Unique-hole cases (v,Ar,Er,Dr,c):", dict(exceptions))
print("Unresolved symbolic cases:", len(unresolved), unresolved[:4], flush=True)

# Directly handle q=8, including every residual deficit triple, not
# just the unique-hole cases. Check the actual length and caps.
checked = 0
for v,m,S in profiles:
    for V in range(v,8,4):
        B = V//4
        ys = {s+4*j for s in S for j in range(B+1) if 1 <= s+4*j <= 8}
        for A,E,D in comps(V,3):
            good = []
            for y in ys:
                x0, x, x5 = 5*y % 8, -y % 8, -2*y % 8
                length = y+x0+4*x+x5
                if x0 <= 7-A and x <= 7-E and x5 <= 7-D:
                    assert 8 <= length <= 40 and length % 8 == 0
                    good.append(y)
            assert good, (m,A,E,D)
            checked += 1
print("q=8 residual instances checked:", checked)
assert not unresolved
print("All dyadic q>=8 covered.")
```
