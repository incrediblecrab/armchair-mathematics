```python
from itertools import combinations, product
from math import comb
import numpy as np

masks = (
    "530005500055100", "540005400055100", "540005500054100",
    "550005300055100", "550005400054100", "550005500053100",
    "550005500054000",
)
T = comb(29, 15)

def gains(d, sizes, project):
    out = {}
    for c in sizes:
        for k in range(c+1):
            out[c,k] = min(
                len({sum(s) % project for s in combinations(row,k)})-1
                for row in combinations(range(d),c)
            )
    return out

sizes = range(1,6)
g5 = gains(15,sizes,5)
g15 = gains(15,sizes,15)
gf = gains(5,sizes,5)

def count(points):
    assert len(set(points)) == len(points) == 29
    v = np.zeros((16,15,15),dtype=np.int64)
    v[0,0,0] = 1
    for x,y in points:
        for k in range(15,0,-1):
            v[k] += np.roll(v[k-1], (x,y), axis=(0,1))
    assert int(v[15].sum()) == T
    return int(v[15,0,0])

for mask in masks:
    m = int(mask,16)
    ys = [y for y in range(15) if (m>>(4*y))&15]
    cs = [(m>>(4*y))&15 for y in ys]
    occ = [k for k in product(*(range(c+1) for c in cs))
           if sum(k)==15 and sum(t*y for t,y in zip(k,ys))%15==0]
    qual = np.array([k for k in occ
                     if sum(g5[c,t] for c,t in zip(cs,k))>=4
                     and sum(g15[c,t] for c,t in zip(cs,k))>=14],dtype=np.int64)
    # The preceding exhaustive search found exactly 18 refinements. Check
    # whether one explicitly reconstructible monochromatic orbit accounts for all 18.
    zs = np.array(list(product(range(3),repeat=len(ys))),dtype=np.int64)
    survivors = {tuple(map(int,z)) for z in zs[np.all(zs@qual.T%3!=0,axis=1)]}
    assert len(survivors)==18
    z = min(survivors)
    assert {(tuple((a*r+b+d*y)%3 for r,y in zip(z,ys)))
            for a in (1,2) for b in range(3) for d in range(3)} == survivors

    can = [k for k in occ if sum(t*r for t,r in zip(k,z))%3==0]
    forced = [(sum(gf[c,t] for c,t in zip(cs,k)),k) for k in can]
    gain,k = max(forced)
    print(mask,"rows (y,size,x mod 3):",list(zip(ys,cs,z)),
          "cancelling occupancies:",len(can),
          "max F5 gain:",gain,"witness k:",k)
    if gain < 4:
        # Enumerate every completion of this representative directly, with no pruning.
        opts = [list(combinations(range(5),c)) for c in cs]
        Ns = []
        for f in product(*opts):
            A = [((10*r+6*h)%15,y)
                 for y,r,X in zip(ys,z,f) for h in X]
            Ns.append(count(A))
        full = [tuple(y for y,t in zip(ys,k0) if t)
                for k0 in can if all(t==0 or t==c==5 for c,t in zip(cs,k0))]
        print("all horizontal completions: N =",Ns,
              "; triples of whole five-point rows giving zero:",full)
        assert all(N>0 for N in Ns)
```
