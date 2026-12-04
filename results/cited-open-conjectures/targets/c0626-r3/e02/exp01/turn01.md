```python
from itertools import combinations_with_replacement, permutations
from collections import Counter

V = range(9)
add = [[3*((a//3+b//3)%3)+(a%3+b%3)%3 for b in V] for a in V]
def layers(seq):
    R = [1]+[0]*6
    for a in seq:
        for j in range(6,0,-1):
            R[j] |= shift[a][R[j-1]]
    return R
shift = [[sum(1<<add[a][b] for b in V if m>>b&1) for m in range(512)] for a in V]
def scale(k,a):
    return 3*((k*(a//3))%3)+(k*(a%3))%3
aff = []
for u,v in permutations(range(1,9),2):
    if v == scale(2,u): continue
    for t in V:
        aff.append(tuple(add[t][add[scale(x//3,u)][scale(x%3,v)]] for x in V))
assert len(set(aff)) == 432
for n in (8,9,10):
    good = {}
    seen = set()
    hist = Counter()
    reps = []
    for S in combinations_with_replacement(V,n):
        if S in seen: continue
        orb = {tuple(sorted(f[x] for x in S)) for f in aff}
        seen.update(orb)
        R = layers(S)
        if R[6]&1: continue
        h = 9-R[4].bit_count()
        hist[h] += len(orb)
        if h: reps.append((S,h,len(orb)))
        good[S] = len(orb)
    print("pairs",n,"profiles",len(seen),"avoiding 6:",sum(good.values()),"orbits",len(good),
          "four-sum holes: labelled counts",sorted(hist.items()))
    print("non-full four-sum orbit reps (digits are base-3 point IDs, holes, orbit size):",
          [(''.join(map(str,S)),h,b) for S,h,b in reps])
```
