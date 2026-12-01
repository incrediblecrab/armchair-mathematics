```python
from itertools import product
from math import comb, prod
import numpy as np

supports = (17, 11, 59, 102)
limits = (1, 2, 4, 3)
grid = list(product(*(range(k+1) for k in limits)))
xs = (0, 1, -1, -2)
fw = [tuple((-1)**(d+1)*sum(x**i for i in range(d+1)) for x in xs)
      for d in range(8)]
hw = [tuple((-x)**d for x in xs) for d in range(8)]
pop = np.array([i.bit_count() for i in range(1 << 17)], dtype=np.uint8)

def labeled_gamma(n):
    cols = [1 << i for i in range(7)] + [s for s,k in zip(supports,n) for _ in range(k)]
    N = 1 << len(cols)
    masks = np.arange(N, dtype=np.int32)
    rank = np.full(N, 7, dtype=np.uint8)
    for T in range(128):
        outside = sum(1 << j for j,s in enumerate(cols) if s & ~T)
        np.minimum(rank, T.bit_count() + pop[masks & outside], out=rank)
    flat = np.ones(N, dtype=bool)
    for j in range(len(cols)):
        b = 1 << j
        R = rank.reshape(-1, 2*b)
        flat.reshape(-1, 2*b)[:, :b] &= R[:, :b] != R[:, b:]
    ranks = rank.tolist()
    F = [None]*N
    F[0] = (1,1,1,1)
    for B in np.flatnonzero(flat)[1:].tolist():
        r = ranks[B]
        sums = [[0,0,0,0] for _ in range(r+1)]
        A = B
        while A:
            A = (A-1) & B
            v = F[A]
            if v is not None:
                row = sums[r-ranks[A]]
                row[0] += v[0]
                row[1] += v[1]
                row[2] += v[2]
                row[3] += v[3]
        F[B] = tuple(sum(fw[d][j]*sums[d][j] for d in range(1,r+1)) for j in range(4))
    # Props. 4.6 and 4.7, evaluated on actual labeled flats.
    h0,h1,hm1,hm2 = (F[-1][j] + sum(hw[d][j]*sums[d][j] for d in range(1,8))
                      for j in range(4))
    a, d = h0, -hm1
    b, rem = divmod(h1-hm2-63*a-9*d, 18)
    assert rem == 0
    c, rem = divmod(hm2-a+2*b+8*d, 4)
    assert rem == 0
    return a,b,c,d

assert labeled_gamma((3,1,4,1)) == (973,63953,281806,80222)
V = {p:labeled_gamma(p) for p in grid}
print("independent labeled-flat computation:", len(V), "interpolation nodes", flush=True)
coeff = {}
for p in grid:
    g = list(V[p])
    for q,h in coeff.items():
        w = prod(comb(i,j) for i,j in zip(p,q))
        for t in range(4):
            g[t] -= w*h[t]
    if any(g):
        coeff[p] = tuple(g)
neg = [343*a-49*b+7*c-d for a,b,c,d in coeff.values()]
pos = [a-b+c-d for a,b,c,d in coeff.values()]
print("nonzero coefficients",len(coeff),"zero",len(grid)-len(coeff))
print("343G(-1/7) coefficient range on nonzero vectors",min(neg),max(neg))
print("G(-1) coefficient range on nonzero vectors",min(pos),max(pos))
print("zero multi-index:",coeff[(0,0,0,0)],neg[0],pos[0])
assert (len(coeff),min(neg),max(neg),min(pos),max(pos)) == (78,-14593,-475,76,2381)
```
