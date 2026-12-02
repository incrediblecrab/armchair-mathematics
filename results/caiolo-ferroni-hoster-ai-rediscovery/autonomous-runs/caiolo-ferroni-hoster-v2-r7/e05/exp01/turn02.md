```python
from pathlib import Path
from math import comb, factorial
from itertools import product
from functools import cache
import json
import sys
import numpy as np

work = Path("chow_free_product_9us_j21u").resolve()
sys.path.insert(0, str(work))
import model as m

m.small_counts = cache(m.small_counts)

def differences(a):
    a = a.copy()
    for axis in range(3):
        v = np.moveaxis(a, axis, 0)
        for k in range(1, len(v)):
            v[k:] = v[k:] - v[k-1:-1]
    return a

def transform(a, matrix, axis):
    v = np.moveaxis(a, axis, 0)
    w = matrix @ v.reshape((len(v), -1))
    return np.moveaxis(w.reshape((len(matrix), *v.shape[1:])), 0, axis)

def evaluate_grid(c, sizes):
    for axis, n in enumerate(sizes):
        c = transform(c, np.array([[comb(i,j) for j in range(c.shape[axis])]
                                   for i in range(n)], dtype=object), axis)
    return c

def shifted_powers(c):
    # Positive common denominator: product of the three coordinate factorials.
    for axis, n in enumerate(c.shape[:3]):
        M = np.zeros((n,n), dtype=object)
        falling = [1]
        for j in range(n):
            M[:j+1,j] = [v*(factorial(n-1)//factorial(j)) for v in falling]
            nxt = [0]*(j+2)
            for k,v in enumerate(falling):
                nxt[k] -= j*v
                nxt[k+1] += v
            falling = nxt
        c = transform(c,M,axis)
    return c

def stats(c):
    ix = np.argwhere(c != 0)
    minus = np.argwhere(c < 0)
    return (len(ix),len(minus),tuple(map(int,ix.max(axis=0))),
            tuple(map(int,minus[0])) if len(minus) else None)

# A flag crosses from small to saturated flats only once. The Gaussian
# multiplicities along its old-space chain have total p-degree <= C(5,2).
# Its nested plane spaces have total Gaussian q-degree <= C(3,2), and
# choosing u<=8 spanning points has degree <=2u (also by its counting bound).
# The largest small flat selects v<=6 line points: v-2 <= nullity <=4.
# If a saturated flat fixes a single line point, that point is the only
# line choice along the entire flag. Thus the respective bounds are 10,19,6.
sizes = (11,20,7)
grid = np.empty((*sizes,5),dtype=object)
for i,j,k in np.ndindex(sizes):
    grid[i,j,k] = m.compressed(i+2,j+2,k+2)[1]
c = differences(grid)
(work/"gamma_newton.json").write_text(json.dumps(c.tolist()))
print("Gamma Newton stats (support, negatives, multidegree, first negative):",
      [stats(c[...,i]) for i in range(5)],flush=True)

big = evaluate_grid(c,tuple(2*n-1 for n in sizes))
for i,j,k in [(11,22,9),(20,38,12),(15,30,7)]:
    assert tuple(big[i,j,k]) == m.compressed(i+2,j+2,k+2)[1]
for i in range(1,4):
    vals = big[...,i]**2 - 4*big[...,i-1]*big[...,i+1]
    nc = differences(vals)
    pc = shifted_powers(nc)
    print("g_i^2 - 4*g_(i-1)*g_(i+1)",i,"base",vals[0,0,0],
          "Newton",stats(nc),"shifted powers",stats(pc),flush=True)

for p,q in product((2,9,64),repeat=2):
    if max(p,q)!=64:
        continue
    print("discriminant/leading-coefficient sweep",p,q,m.sweep(p,q),flush=True)
```
