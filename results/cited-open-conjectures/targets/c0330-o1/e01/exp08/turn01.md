```python
from itertools import combinations_with_replacement, product
import numpy as np

# Every edge of K_s join P_k belongs to a K_{s+2}: take the center
# and a path edge incident to its path endpoint(s). Thus each repaired
# nonedge needs an s-clique in its ORIGINAL common neighborhood.
x, y = np.meshgrid(np.arange(1, 25), np.arange(1, 25), indexing="ij")
types = list(product(range(1, 6), repeat=2))
tested = eligible = survivors = 0
best = None
for pairs in combinations_with_replacement(types, 4):
    aa, bb = zip(*pairs)
    A, B = sum(aa), sum(bb)
    h = [max(a, b) for a, b in pairs]
    # Min common-neighborhood clique number over each of the four
    # X--A_i, four Y--B_i, and four A_i--B_i repairs, respectively.
    cap = np.minimum(np.maximum(y, B-max(bb)), np.maximum(x, A-max(aa)))
    cap = np.minimum(cap, sum(h)-max(h))
    n = x+y+A+B
    m = n-cap
    D = x*A+y*B+sum(a*b for a, b in pairs)
    # Theorem 2.1 gives sat(m,P_k) <= m-1 throughout its domain.
    # This tests the most favorable s and even allows that upper bound
    # for the path term irrespective of k.
    gap = (m-1)*(m-2)//2-D
    ok = cap >= 4
    tested += cap.size
    eligible += int(ok.sum())
    survivors += int(np.count_nonzero(ok & (gap < 0)))
    if np.any(ok):
        masked = np.where(ok, gap, 10**12)
        i, j = np.unravel_index(masked.argmin(), masked.shape)
        item = (int(gap[i,j]), int(x[i,j]), int(y[i,j]), pairs,
                int(cap[i,j]), int(m[i,j]), int(D[i,j]))
        if best is None or item < best:
            best = item
print("templates up to simultaneous index permutations:", tested)
print("admit s>=4 under all twelve necessary repair conditions:", eligible)
print("survive relaxed strict surplus:", survivors)
print("minimum (gap,x,y,(a_i,b_i),s_cap,m,D):", best)
```
