```python
import numpy as np
from itertools import product, combinations_with_replacement
from collections import Counter

# Universal block-family grid: f=q/9 is odd. Only the diagonal selections
# and the initial signed imbalances must be multiples of f. Opposite pairs
# subsequently fill the length in steps of 2, not 2f.
l = 9
grid = np.indices((l,l,l), dtype=np.int16)
s,t,u = grid
U = s+t+u
H = np.array(list(combinations_with_replacement(range(l),3)), dtype=np.int16)
x,y,z = (col[:,None,None,None] for col in H.T)
R1 = U % l
R2 = (x*s+y*t+z*u) % l
R3 = (x*x*s+y*y*t+z*z*u) % l
index = (2*((R1*l+R2)*l+R3) + ((45-U)%2)).astype(np.int32)
res = np.minimum(grid,l-grid)
odd = np.arange(2)
stats = Counter()
bymin = Counter()
sample = None
for n1 in range(1,4):
    for n2 in range(1,5-n1):
        sizes = (n1,n2,5-n1-n2)
        blockopts = [list(combinations_with_replacement(range(l),n)) for n in sizes]
        smallest = sum(n*r for n,r in zip(sizes,res))
        loc = Counter()
        for blocks in product(*blockopts):
            B = sum(blocks,())
            M = sum(B)
            if 2*M+24 < 78: continue
            # 13 capacity rounding remainders: rounded length >= 78.
            possible = 2*M+U >= 78
            loc["boxes"] += int(possible.sum())*len(H)
            ok = np.logical_and.reduce([b[0]>=r for b,r in zip(blocks,res)])
            flip = np.minimum.reduce([np.where(b[-1]>=9-r,9-2*r,100)
                                      for b,r in zip(blocks,res)])
            P = np.where(ok[...,None], smallest[...,None] +
                         np.where((smallest[...,None]%2)!=odd,flip[...,None],0),100)
            lengths = P.ravel()[index]
            # Score = (minimal absolute imbalance - selected diagonal length)/f.
            score = np.where(lengths+U<=45,lengths-U,100).astype(np.int8)
            for axis in (1,2,3):
                np.minimum.accumulate(score,axis=axis,out=score)
            # 2*actual_axis_pair_count-5q = 5q-5-D. Upper bounds on D:
            # 3q-4 (odd), f*(sum(diagonal floors)+3)-3, and 10q-5-2f*M.
            bound = np.maximum(np.maximum(17,41-U),2*M-45)
            miss = possible & (score>bound)
            loc["grid_miss"] += int(miss.sum())
            if not np.any(miss): continue

            # Independent sufficient certificates for boxes missed by the grid.
            # For D<=q, all m_i>=floor(q/2)+1. Put g_j=q-max m in
            # block j. A height-zero type needs at most g_1 copies; any
            # nonzero height needs at most g=min(g_1,g_2) copies, since
            # g<=q/3 and a nonzero step attains distance >=g within g steps.
            # Once a pivot can flip sign representative, total imbalance
            # <=4*floor(q/2)+q <=3q-2. This also works for D<=2q-3
            # whenever the stated axis and pivot bounds hold.
            # Pool equal true heights; witness-free limits would sum to at
            # most g_1-1+2*(g-1) < D=35+2*sum(q-4-m_i).
            cert = U+3<=9
            if min(B)>=5:
                if max(blocks[0][-1],blocks[1][-1])>=6:
                    cert = cert | (U<=15) | (M>=36)
                # Select min(max diagonal capacity,floor(q/2)) copies
                # of a largest column and flip on the first block if needed.
                # If cmax>=g_1, the absolute imbalance is <=3q-2-selected,
                # within the length bounds since D<=3q-4 and D<=3*cmax.
                b1 = blocks[0][-1]
                cert = cert | (b1+np.maximum.reduce(grid)>=9) | (
                    np.maximum(U,80-2*M)>=3*(9-b1))
            left = miss & ~cert
            nleft = int(left.sum())
            loc["left"] += nleft
            if nleft:
                bymin[min(B)] += nleft
                if sample is None:
                    j,a,b,c = np.argwhere(left)[0]
                    sample = sizes,blocks,H[j].tolist(),(int(a),int(b),int(c))
                # If a true axis is absent, two of the thirteen rounding
                # remainders are zero, strengthening 78 to 80.
                if min(B)==0:
                    loc["possible_absent_axis_left"] += int((left & (2*M+U>=80)).sum())
        stats.update(loc)
        print("sizes, rounded boxes, grid misses, residual after direct bounds, possible absent-axis residual:",
              sizes,*(loc[k] for k in ("boxes","grid_miss","left","possible_absent_axis_left")),flush=True)
print("totals:",dict(stats),"residual by smallest axis floor:",sorted(bymin.items()))
print("first residual (not a counterexample):",sample)
```
