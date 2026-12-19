```python
from itertools import combinations
from functools import cache
from collections import Counter
import random

n = 40
L = (0,6,0,6,0,6,0,0)
U = (7,7,1,7,1,7,1,7)
Q = (0,2,4,6,7,32,33,35,37,39)

def seed(x, y):
    if x > y:
        x, y = y, x
    i, r = divmod(x, 8)
    j, s = divmod(y, 8)
    if i == j: return False
    if (i,j) == (0,1): return L[r] <= s
    if (i,j) in ((1,2),(2,3)): return r < s
    if (i,j) == (3,4): return r <= U[s]
    if (i,j) == (0,4): return L[r]+2 > U[s]
    return True

edges = list(combinations(range(n), 2))
blue = {e for e in edges if seed(*e)}
assert len(blue) == 507 and not (set(combinations(Q,2)) & blue)
print("seed degrees:", [sum(v in e for e in blue) for v in range(n)])

def paths(cut, reflected):
    order = [(cut+i)%n for i in range(n)]
    if reflected:
        order.reverse()
    @cache
    def dp(i,j,k,left):
        if seed(order[i],order[j]): return 0
        if k == 2: return 1
        if left:
            return sum(dp(h,j,k-1,False) for h in range(i+1,j-k+3))
        return sum(dp(i,h,k-1,True) for h in range(i+k-2,j))
    return sum(dp(i,j,10,True) for i in range(n) for j in range(i+9,n))

counts = [(paths(c,False),paths(c,True)) for c in range(n)]
print("seed (I,R) by first vertex:", list(enumerate(counts)))
assert counts[0] == (1,1)

idx = {e:i for i,e in enumerate(edges)}
qedges = list(combinations(Q,2))
supports = {e:[] for e in qedges}
C = 0
for a,b,c,d,e in combinations(range(n),5):
    cyc = ((a,b),(b,c),(c,d),(d,e),(a,e))
    red = [t for t in cyc if t not in blue]
    if not red:
        C += 1
    elif len(red) == 1 and red[0] in supports:
        supports[red[0]].append(sum(1 << idx[t] for t in cyc if t != red[0]))
print("seed C (all cuts):", C)
assert C == 0

# A disjoint packing of four-edge supports lower-bounds the deletions
# necessary if the corresponding Q edge is added, irrespective of cut.
rng = random.Random(407)
rows = []
for edge, ss in supports.items():
    best = 0
    for _ in range(24):
        rng.shuffle(ss)
        used = k = 0
        for s in ss:
            if not used & s:
                used |= s
                k += 1
        best = max(best,k)
    rows.append((edge,len(ss),best))
print("Q edge, single-addition perimeters, certified deletion lower bound:", rows)
print("packing lower-bound histogram:", sorted(Counter(k for _,_,k in rows).items()))
```
