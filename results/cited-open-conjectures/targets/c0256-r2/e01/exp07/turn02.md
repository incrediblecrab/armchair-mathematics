```python
from math import gcd
import numpy as np

k = 2
N = 2 ** (6*k + 2)
m = (N - 1) // 3
h = (m - 6) // 8
units = [d for d in range(1, m) if gcd(d, m) == 1]

# Bit positions are boxes in (b/m,u/m,v/m). A set bit guarantees
# membership for EVERY parameter in the box, not merely its midpoint.
def membership_masks(G):
    boxes = np.array([(b,u,v) for b in range(G)
                      for u in range(G) for v in range(u,G)])
    b,u,v = boxes.T
    result = []
    for w in range(G):
        row = []
        for r in range(3):
            good = np.ones(len(b), dtype=bool)
            # If dx/m mod 1 and b/m lie in bins w,b, their sum mod 1
            # can lie only in one of these two bins.
            for carry in (0,1):
                t = (w+b+carry) % G
                low = (t > u).astype(int) + (t > v)
                high = (t >= u).astype(int) + (t >= v)
                for f in range(3):
                    allowed = ((r-f) % 3 == 1) | (
                        ((r-f) % 3 == 2) & (8*t >= G))
                    good &= (low > f) | (high < f) | allowed
            row.append(int.from_bytes(np.packbits(good, bitorder='little'),
                                      'little'))
        result.append(row)
    return result, (1 << len(b)) - 1

# Prefer witnesses spread across the modulus; the order is a permutation.
order = [(7919*j) % N for j in range(1,N)]
left = units
print("N,m,max_h,size,bound,units:", N,m,h,2*m-h,5*N//8,len(units))
for G, budget in [(24,1024), (32,4096), (48,N-1)]:
    if not left:
        break
    M, full = membership_masks(G)
    # Index masks by residue so the inner loop uses no bin arithmetic.
    table = [[M[G*w//m][r] for w in range(m)] for r in range(3)]
    nxt = []
    worst = patches = 0
    worst_d = None
    for d in left:
        live = full
        for j,x in enumerate(order[:budget],1):
            y,z = 2*x % N, 3*x % N
            live &= ~(table[x%3][d*x%m] & table[y%3][d*y%m]
                      & table[z%3][d*z%m])
            if not live:
                if j > worst:
                    worst, worst_d = j,d
                break
        if live:
            nxt.append(d)
            patches += live.bit_count()
    print("G,budget,units in,units unresolved,unresolved boxes,"
          " longest successful prefix,its d:",
          G,budget,len(left),len(nxt),patches,worst,worst_d, flush=True)
    left = nxt
print("unresolved d (first 60):", left[:60])
print("exact parameter tuples at max h:", len(units)*m*(m+1)*(m+2)//2)
```
