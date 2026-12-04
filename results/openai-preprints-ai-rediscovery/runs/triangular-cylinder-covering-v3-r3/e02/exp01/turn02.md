```python
from itertools import combinations, product
from collections import Counter

pairs = tuple(combinations(range(4), 2))

def compositions(s, d):
    if d == 1:
        yield (s,)
    else:
        for i in range(s + 1):
            for tail in compositions(s - i, d - 1):
                yield (i,) + tail

for n in (2, 4, 6, 8):
    tiles = {(i,j,a,b,h) for i,j in pairs for a in range(n)
             for b in range(n-a) for h in (0,1) if a+b+1+h <= n}
    cover = {t for t in tiles if t[:2] in ((0,1),(2,3))
             and t[2]+t[3]+1+t[4] <= n//2}
    loads = Counter()
    cells = mass = 0
    for r in range(1, min(3,n)+1):
        reps = ([(4*r,)*4] if r != 2 else
                [(8+s+t+u, 8+s-t-u, 8-s+t-u, 8-s-t+u)
                 for s,t,u in product((-1,1), repeat=3)])
        for k in compositions(n-r, 4):
            # Density 2 on the central octahedron max(x_i) <= 1/2,
            # 1 elsewhere. In barycentric dx0 dx1 dx2, cell volume is
            # 1/(6n^3) for r=1,3 and 1/(12n^3) for each r=2 octant.
            # Dual weight = 2n^2 * density * volume, in units of 1/(6n).
            w = (1 + int(max(k) < n//2)) * (1 if r == 2 else 2)
            for f in reps:
                row = {(i,j,k[i],k[j],int(f[i]+f[j] > 16)) for i,j in pairs}
                assert row <= tiles and row & cover
                cells += 1
                mass += w
                for tile in row:
                    loads[tile] += w
    assert set(loads) == tiles and max(loads.values()) == 6*n
    assert mass == len(cover)*6*n and 2*len(cover) == n*n
    print(f"n={n}: cells={cells}, tiles={len(tiles)}, "
          f"exact primal=dual={len(cover)}, dual denominator={6*n}, "
          f"saturated tile constraints={sum(v==6*n for v in loads.values())}")
```
