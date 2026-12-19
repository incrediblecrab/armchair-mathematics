```python
from itertools import product, combinations, permutations
from collections import Counter, defaultdict
from functools import cache

# Site i represents (i//3,i%3). A histogram digit counts intact pairs.
P = range(9)
add = [[3*((i//3+j//3)%3)+(i%3+j%3)%3 for j in P] for i in P]
neg = [3*((-i//3)%3)+(-i)%3 for i in P]  # overwritten explicitly below
neg = [3*((-(i//3))%3)+(-(i%3))%3 for i in P]
pw = [3**i for i in P]
lines = [(i,j,k) for i,j,k in combinations(P,3) if add[add[i][j]][k]==0]
assert len(lines)==12

@cache
def pack(h):
    # Return (pair-only success, mask of usable singleton-quadruple sums).
    # If h has R terms, the target is (R-2)//3 blocks after stripping.
    r = [(h//p)%3 for p in pw]
    R = sum(r)
    if R==2:
        return True, 511
    pair = False
    mask = 0
    for i,j,k in lines:
        if r[i] and r[j] and r[k]:
            ok,m = pack(h-pw[i]-pw[j]-pw[k])
            if ok:
                return True,511
            mask |= m
    seq = [i for i in P for _ in range(r[i])]
    total = 0
    for x in seq:
        total = add[total][x]
    if R==5:
        # Last block: quadruple + one pair, or quadruple + four pairs.
        for x in seq:
            mask |= 1<<neg[x] | 1<<neg[add[total][neg[x]]]
    if R==8:
        # Last two blocks: six intact pairs, and quadruple + one pair.
        # The two pairs outside the six must sum to the total.
        for x,y in combinations(seq,2):
            if add[x][y]==total:
                mask |= 1<<neg[x] | 1<<neg[y]
    return pair,mask

aff = []
for a,b,c,d in product(range(3),repeat=4):
    if (a*d-b*c)%3:
        for u,v in product(range(3),repeat=2):
            aff.append(tuple(3*((a*(i//3)+b*(i%3)+u)%3)+
                             (c*(i//3)+d*(i%3)+v)%3 for i in P))
assert len(set(aff))==432
stats = Counter()
reps = defaultdict(list)
seen = set()
for h in range(3**9):
    r = tuple((h//p)%3 for p in pw)
    R = sum(r)
    if R%3!=2:
        continue
    ok,mask = pack(h)
    holes = 9-mask.bit_count()
    stats[R, "total"] += 1
    stats[R, "pair_only"] += int(ok)
    stats[R, "all_quad_targets"] += int(mask==511)
    if holes and h not in seen:
        orbit = {sum(r[i]*pw[g[i]] for i in P) for g in aff}
        seen.update(orbit)
        reps[R,holes].append(("".join(map(str,r)),len(orbit),
                              tuple(i for i in P if not (mask>>i)&1)))
print("R, histograms, pair-only successes, successes for every quadruple sum")
for R in (2,5,8,11,14,17):
    print(R,*(stats[R,k] for k in ("total","pair_only","all_quad_targets")))
print("Exceptional affine orbits: (R,number of holes): (histogram, orbit size, missing quadruple sums)")
for k,rows in sorted(reps.items()):
    print(k,rows)
```
