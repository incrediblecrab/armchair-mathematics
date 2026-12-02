```python
from itertools import product, permutations, combinations_with_replacement
from collections import Counter
from math import comb

def comps(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for tail in comps(n - i, k - 1):
                yield (i,) + tail

# Since 23 is odd, translating by the XOR of all binary labels
# makes that XOR zero, uniquely. Only GL(3,2) then remains.
GL2 = []
for a, b, c in permutations(range(1, 8), 3):
    if c != a ^ b:
        GL2.append(tuple((a if x & 1 else 0) ^ (b if x & 2 else 0) ^
                         (c if x & 4 else 0) for x in range(8)))
assert len(GL2) == 168
for O in ({0, 4, 5, 6, 7}, set(range(1, 8))):
    stab = [p for p in GL2 if {p[i] for i in O} == O]
    pairs = (23 - len(O)) // 2
    reps, sizes = [], Counter()
    seen = set()
    for q in comps(pairs, 8):
        if q in seen:
            continue
        orb = {tuple(q[i] for i in p) for p in stab}
        seen.update(orb)
        sizes[len(orb)] += 1
        reps.append(tuple(2*q[i] + int(i in O) for i in range(8)))
    assert len(seen) == comb(pairs + 7, 7)
    print("binary odds, stabilizer, profiles, orbit sizes:", len(O), len(stab),
          len(reps), sorted(sizes.items()))
    print("profiles by largest multiplicity:", sorted(Counter(map(max, reps)).items()))

# Exact Boolean coefficient support for fixed-length sums in F_3^2.
add = [[3*((i//3+j//3)%3) + (i%3+j%3)%3 for j in range(9)] for i in range(9)]
shift = [[sum(1 << add[g][j] for j in range(9) if s >> j & 1)
          for s in range(512)] for g in range(9)]
aff = []
for a, b in permutations(range(1, 9), 2):
    if b == add[a][a]:
        continue
    for t in range(9):
        A, B = (0, a, add[a][a]), (0, b, add[b][b])
        aff.append(tuple(add[t][add[A[x//3]][B[x%3]]] for x in range(9)))
assert len(set(aff)) == 432
for r in (9, 8):
    hist, seen, exceptional = Counter(), set(), []
    for B in combinations_with_replacement(range(9), r):
        if B in seen:
            continue
        orb = {tuple(sorted(p[x] for x in B)) for p in aff}
        seen.update(orb)
        d = [1] + [0]*6
        for g in B:
            for k in range(6, 0, -1):
                d[k] |= shift[g][d[k-1]]
        if d[6] & 1:
            continue
        holes = 9 - d[4].bit_count()
        hist[holes, "orbits"] += 1
        hist[holes, "labelled multisets"] += len(orb)
        if holes:
            exceptional.append((B, tuple(i for i in range(9) if not d[4] >> i & 1)))
    assert len(seen) == comb(r + 8, 8)
    print("pair count", r, "six-zero-free, classified by four-sum holes:", sorted(hist.items()))
    print("exceptional (B, missing four-sums), first 25:", exceptional[:25])
```
