```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from functools import reduce
from operator import xor

# Remove the dependence on the reported 42-term base wherever possible.
# A repeated divided label gives a zero four. If four OTHER divided
# labels XOR to zero, they give a disjoint zero eight. The remaining
# 34 terms contain a zero 16 or 24: mark length in C16 to get 16 or
# 32, and inside a zero 32 the C8 marking on 26 terms gives 8,16,24;
# complement an 8 to get 24. Hence the original sequence has a zero
# 28 (4+8+16 or 4+24). This test is unconditional.

def sx(a):
    return reduce(xor, a, 0)

def disjoint_four_eight(B):
    for x in set(B):
        if B.count(x) >= 2:
            rest = list(B)
            rest.remove(x)
            rest.remove(x)
            if any(sx(q) == 0 for q in combinations(rest, 4)):
                return True
    return False

# If this test fails after deleting two equal labels, the remaining
# labels form a Sidon support with at most ONE repeated point, occurring
# at most three times. Enumerate ALL frame-normalized Sidon supports.
# Every affine rank-d support contains a frame equivalent to 0,units.
# Keep one representative under permutations of that frame.
def sidon_classes(d):
    F = (0,) + tuple(1 << i for i in range(d))
    seen = set()
    reps = []
    norm = Counter()
    maps = []
    for p in permutations(F):
        maps.append(tuple(p[0] ^ sx(p[i+1] ^ p[0] for i in range(d) if x >> i & 1)
                          for x in range(1 << d)))

    def visit(extra, pool, diff):
        norm[len(F)+len(extra)] += 1
        if extra not in seen:
            reps.append(F+extra)
            for g in maps:
                seen.add(tuple(sorted(g[x] for x in extra)))
        for i,x in enumerate(pool):
            new = {x ^ y for y in F+extra}
            if not (diff & new):
                visit(extra+(x,),pool[i+1:],diff | new)

    visit((), sorted(set(range(1 << d))-set(F)),
          {x ^ y for x,y in combinations(F,2)})
    return reps, norm

classes = {}
for d in range(7):
    reps, norm = sidon_classes(d)
    classes[d] = reps
    print("rank",d,"normalized Sidon supports",sorted(norm.items()),
          "maximum size including repeats",max(norm)+2,flush=True)
assert max(len(S) for reps in classes.values() for S in reps) == 9
print("Thus for m>=14 a repeated label always gives disjoint zero 4 and 8.")

# At m=12,13 the other 10 or 11 labels might still be four-XOR-free.
# Enumerate their supports, the repeated site, and BOTH deleted labels
# (which can be any common point in the full ambient space).
low = [sum(1 << x for x in range(64) if not x & (1 << j)) for j in range(6)]
def shift(bits, v):
    while v:
        k = v & -v
        w = low[k.bit_length()-1]
        bits = ((bits & w) << k) | ((bits >> k) & w)
        v -= k
    return bits

all64 = (1 << 64)-1
for m in (12,13):
    Bset = set()
    for d, reps in classes.items():
        for S in reps:
            e = m-2-len(S)
            if not 0 <= e <= 2:
                continue
            assert d == 6
            for y in (S if e else (0,)):
                for x in range(64):
                    Bset.add(tuple(sorted(S+(y,)*e+(x,x))))
    lengths = list(range(8,46-2*m-6+1,2))
    hits = Counter()
    bad = []
    for B in sorted(Bset):
        if disjoint_four_eight(B):
            hits["disjoint 4+8"] += 1
            continue
        layers = [1]+[0]*m
        for i,x in enumerate(B):
            for j in range(i+1,0,-1):
                layers[j] |= shift(layers[j-1],x)
        # Sidorenko supplies a parity-zero leftover block of ANY listed
        # length l. A full (28-l)/2 layer absorbs its arbitrary carry.
        good = tuple(l for l in lengths if layers[(28-l)//2] == all64)
        if good:
            hits[good] += 1
        else:
            bad.append(B)
    print("m",m,"normalized marked label tables",len(Bset),"exclusions",
          sorted(hits.items(),key=str),"unresolved",len(bad),"first",bad[:1],flush=True)

# The hybrid matching proofs at m=3..11 used distinctness only to
# force a lower bound on affine rank, except for the special m=11,
# rank-four table. Determine precisely which new low-rank tables a
# repeated label can leave. At m>=9, rank <=3 is impossible without
# disjoint 4+8: after deletion at most 4+2=6 labels can remain.
# At m=11 rank 4 similarly permits at most 6+2=8 remaining labels.
for m in range(3,12):
    unresolved = []
    for d in range(3):
        if (m <= 6 and d >= (m-1)//2):
            continue
        for B in combinations_with_replacement(range(1 << d),m):
            if len(set(B)) == m or disjoint_four_eight(B):
                continue
            # Normalize 0,e_i into the support and quotient by AGL(d,2).
            # For d<=2, AGL is the full permutation group of its points.
            multiplicities = tuple(B.count(x) for x in range(1 << d))
            if multiplicities != tuple(sorted(multiplicities,reverse=True)):
                continue
            if len(set(B)) < d+1:
                continue
            unresolved.append((d, tuple(x for x in multiplicities if x)))
    print("m",m,"exceptional low-rank multiplicity tables",unresolved)
```
