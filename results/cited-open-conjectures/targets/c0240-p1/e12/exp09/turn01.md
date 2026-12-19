```python
import numpy as np
from itertools import product

L = (0, 1, 3)
def instance(m, full, a, b, delta):
    n = 7*m
    D = [k for k in range(n) if k % m in full or
         (k % m == a and k % 7 in L) or
         (k % m == b and (delta-k) % 7 in L)]
    universe = (1 << n)-1
    w = {universe: 1}
    for x in D:
        p = sum(1 << ((x-z) % n) for z in D)
        v = w.copy()
        for mask, count in w.items():
            t = mask & p
            v[t] = v.get(t, 0) + count
        w = v
    assert sum(w.values()) == 1 << len(D)
    allw = {}
    for mask, count in w.items():
        if mask not in allw:
            t = mask
            for _ in range(n):
                allw[t] = count
                t = ((t << 1) & universe) | (t >> (n-1))
        assert allw[mask] == count
    assert sum(k.bit_count()*v for k,v in allw.items()) == n*(1 << len(D))
    return w, allw

for delta in range(7):
    star, weights = instance(5, (0,1), 2, 4, delta)
    M = np.array(list(weights), dtype=np.uint64)
    A = np.array(list(weights.values()), dtype=np.int64)
    O = A * ((M & 1) == 0)
    def placed(i,h):
        k = next(k for k in range(35) if k%7 == i%7 and k%5 == h%5)
        return (M & np.uint64(1 << k)) != 0
    options = []
    for i in range(7):
        row = []
        for h in range(2):
            x,y,z = placed(i,h), placed(i+1,h), placed(i,h+1)
            row.extend((x, (x&y)|(x&z)|(y&z)))
        options.append(row)
    for sign in (1,-1):
        lines = [tuple((i+sign*j)%7 for j in L) for i in range(7)]
        def pool(sites):
            return np.logical_or.reduce([sites[i]&sites[j]&sites[k] for i,j,k in lines])
        univ = pool([np.logical_or.reduce(opts) for opts in options])
        # Each line bound is maximized over its own three site choices.
        linebound = 0
        for i,j,k in lines:
            linebound += max(O[x&y&z].sum() for x,y,z in product(options[i],options[j],options[k]))
        sample = []
        for q in ([0]*7, [1]*7, [2]*7, [3]*7, [0,1,2,3,0,1,2]):
            selected = pool([r[c] for r,c in zip(options,q)])
            sample.append(int(O[selected].sum()))
        print("delta,sign",delta,sign,"mask counts star/all",len(star),len(weights),
              "private",star.get(1,0),"universal all/out",int(A[univ].sum()),int(O[univ].sum()),
              "sum-max-line-out",int(linebound),"sample W",sample,flush=True)
```
