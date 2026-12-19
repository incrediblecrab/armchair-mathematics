```python
from itertools import product, islice
from math import prod
import numpy as np

# h=q/4. Search the E=0, syndrome=0 cache first: x=h*Z,
# with Z having margins divisible by 4. Since h is even for q>=8,
# every dyadic twist vanishes on x, regardless of its matrix B.
# For m_i=q-1-delta_i, floor(m_i/h)=3-floor(delta_i/h).
# It suffices to test the maximal total coarse deficit D: every table
# with a smaller deficit dominates at least one table tested at D.

def deficits(n, d):
    if n == 1:
        if 0 <= d <= 3:
            yield (d,)
        return
    for v in range(max(0, d-3*(n-1)), min(d, 3)+1):
        for rest in deficits(n-1, d-v):
            yield (v,) + rest

def margins(n, k, upper):
    a = [v for v in product(range(upper+1), repeat=n) if sum(v)==k]
    return np.array(sorted(a, key=lambda v: sum(x*x for x in v)), dtype=np.int16)*4

def search(R, k, D, puncture):
    cells = [(i,j) for i in range(R) for j in range(4)
             if not puncture or (i,j)!=(0,0)]
    ii, jj = zip(*cells)
    I = np.array([[(mask>>i)&1 for i in range(R)]
                  for mask in range(1,1<<R)], dtype=np.int16)
    row_demands = margins(R,k,3) @ I.T
    col_margins = margins(4,k,(3*R)//4)
    gen = deficits(len(cells),D)
    tested = missed = 0
    first = None
    while batch := list(islice(gen,2048)):
        U = np.zeros((len(batch), R, 4), dtype=np.int16)
        U[:,ii,jj] = 3-np.array(batch, dtype=np.int16)
        tested += len(U)
        live = np.arange(len(U))
        supplies = I @ U
        for b in col_margins:
            # Integral transportation criterion, for every row subset A:
            # demand(A) <= sum_j min(b_j, U(A,j)).
            bounds = np.minimum(supplies[live],b).sum(axis=2)
            hit = np.zeros(len(live),dtype=bool)
            for demand in row_demands:
                hit |= (bounds >= demand).all(axis=1)
                if hit.all():
                    break
            live = live[~hit]
            if not len(live):
                break
        missed += len(live)
        if first is None and len(live):
            first = U[live[0]].tolist()
    # Independent coefficient count checks exhaustiveness of the enumeration.
    coeff = [1]+[0]*D
    for _ in cells:
        coeff = [sum(coeff[max(0,j-3):j+1]) for j in range(D+1)]
    assert tested == coeff[D]
    print(dict(rows=R, k=k, coarse_deficit=D, tested=tested,
               feasible=tested-missed, missed=missed, first_miss=first), flush=True)

# Raw deficit 2q-7 on 12 cells: floor((2q-7)/h)=4,6,7 respectively.
for D in (4,6,7):
    search(3,5,D,False)

# Untwisted comparison, one missing cell, 15 active cells:
# raw deficit 3q-9=15 at q=8, hence maximal coarse deficit 7.
search(4,6,7,True)
```
