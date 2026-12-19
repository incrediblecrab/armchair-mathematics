```python
from collections import Counter
from itertools import product
import numpy as np

def search(h):
    caps = (2*h-1, h-1, h-1)
    budget = 4*h-8
    rows = sorted((sum(caps)-sum(m), m) for m in product(*(range(c+1) for c in caps)))
    margins = [(a,b,6-a-b) for a in range(7) for b in range(7-a)]
    masks = {
        (j,lo,hi): sum(1 << i for i,c in enumerate(margins) if lo <= c[j] <= hi)
        for j in range(3) for lo in range(7) for hi in range(7)
    }
    data = [(d,m,tuple(max(0,2*h-sum(m)+v) for v in m))
            for d,m in rows if 2*d <= budget]
    hist = Counter()
    best, example = 29, None
    for i,(di,mi,li) in enumerate(data):
        if 4*di > budget:
            break
        for j in range(i,len(data)):
            dj,mj,lj = data[j]
            if di+3*dj > budget:
                break
            u0,u1,u2 = (a+b for a,b in zip(mi,mj))
            l0,l1,l2 = (a+b+h-1 for a,b in zip(li,lj))
            for k in range(j,len(data)):
                dk,mk,lk = data[k]
                if di+dj+2*dk > budget:
                    break
                # These are exactly the triples extendible by a fourth,
                # no denser row. Ask for 2h terms from each of the three.
                mask = (masks[0,(l0+lk[0])//h,(u0+mk[0])//h] &
                        masks[1,(l1+lk[1])//h,(u1+mk[1])//h] &
                        masks[2,(l2+lk[2])//h,(u2+mk[2])//h])
                count = mask.bit_count()
                hist[count] += 1
                if count < best:
                    best = count
                    d4 = budget-di-dj-dk
                    m4 = next(m for d,m in rows if d == d4 and (d4 > dk or m >= mk))
                    example = (mi,mj,mk,m4)
    coeff = [1]+[0]*budget
    for c in caps*4:
        coeff = [sum(coeff[max(0,s-c):s+1]) for s in range(budget+1)]
    print("h", h, "ordered tables", coeff[-1], "extendible densest triples", sum(hist.values()),
          "failed triples", hist[0], "minimum feasible column-margin count", best)
    print("example attaining minimum", example)
    return example

M = search(4)
search(8)

# Independent indexed count for the printed h=4 example, in the original group.
dp = np.zeros((25,8,8,4,4), dtype=np.int64)
dp[0,0,0,0,0] = 1
for (x,y),row in zip(((0,0),(1,0),(0,1),(1,1)), M):
    for (b,c),mult in zip(((0,0),(1,0),(0,1)),row):
        g = (x,y,b+x*y,c+x*y)
        for _ in range(mult):
            dp[1:] += np.roll(dp[:-1], g, axis=(1,2,3,4))
print("h=4 example: indexed N_8, N_24 =", int(dp[8,0,0,0,0]), int(dp[24,0,0,0,0]))
```
