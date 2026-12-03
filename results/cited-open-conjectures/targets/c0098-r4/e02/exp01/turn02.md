```python
from itertools import combinations
from functools import cache

p = 17
F = range(1, p)
inv = {a: pow(a, -1, p) for a in F}

# Two planes: diagonal quotient transformations scale the two supports
# independently. Use the least bitmask in each multiplicative orbit.
g = [pow(3, j, p) for j in range(16)]
assert set(g) == set(F)
def rot(m, j):
    j %= 16
    return ((m << j) | (m >> (16-j))) & 65535

@cache
def supports(n):
    ans = []
    for J in combinations(range(16), n):
        m = sum(1 << j for j in J)
        if all(m <= rot(m, j) for j in range(1, 16)):
            ans.append((m, J))
    return ans

for a, b in [(6, 8), (7, 7)]:
    tested = 0
    survivors = []
    for y, Jy in supports(b):
        shifts = [rot(y, -j) for j in range(16)]
        for x, Jx in supports(a):
            if a == b and x > y:
                continue
            tested += 1
            qmask = 0
            for j in Jx:
                qmask |= shifts[j]
                if qmask.bit_count() > 8:
                    break
            else:
                survivors.append((tuple(sorted(g[j] for j in Jx)),
                                  tuple(sorted(g[j] for j in Jy)),
                                  qmask.bit_count()))
    print("two planes:", (a,b), "orbit pairs tested:", tested,
          "survivors (X,Y,exterior bound):", survivors)

# Four planes: order the planes separately for each shape. Keep only the
# indicated two levels in planes 0,1,2. A rejected partial profile has no
# extension. h[i] is the minimum occupancy of its two retained levels.
# The shared scalar on the quotient puts one retained level of plane 0 at 1.
cases = [
    ("3311 and three 11", (5,3,3,3), (3,1,1), 2),
    ("11 and three 22", (4,4,4,3), (2,2,2), 1),
    ("11 and three 22", (4,4,5,3), (2,2,2), 0),
    ("11 and three 22", (4,4,4,4), (2,2,2), 0),
    ("2 and three 22", (4,4,4,4), (2,2,2), 0),
    ("two 21 and two 22", (4,4,4,4), (2,2,1), 0),
]
levels = list(combinations(F, 2))
for label, K, h, e in cases:
    first_pairs = 0
    forks = 0
    first_ray_parameters = set()
    for t in range(2,17):
        # Ordered rays are (1,0), (0,1), (1,1), (1,t).
        dirs = (0,17,1,t)
        vs = ((1,0),(0,1),(1,1),(1,t))
        def pair_table(j):
            x,y = vs[j]
            table = {}
            for q in F:
                u,v = (q*x-1)%17, q*y%17
                ray = 17 if not u else v*inv[u]%17
                table[q] = dirs.index(ray) if ray in dirs else -1
            assert len({(17 if (q*x-1)%17==0 else
                         q*y*inv[(q*x-1)%17]%17) for q in F}) == 16
            return table
        tabs = [None, pair_table(1), pair_table(2)]
        def fits(j, C, D):
            # All retained levels use their stated lower heights. Distinct
            # q give distinct rays, so count each q once, within this pair only.
            w = h[0]+h[j]-1
            Q = {d*inv[c]%17 for c in C for d in D}
            outside = 0
            for q in Q:
                k = tabs[j][q]
                if k == -1:
                    outside += w
                elif w > K[k]:
                    return False
            return outside <= e
        for z in range(2,17):
            C = (1,z)
            n1 = sum(fits(1,C,D) for D in levels)
            if n1:
                first_pairs += n1
                first_ray_parameters.add(t)
                n2 = sum(fits(2,C,D) for D in levels)
                forks += n1*n2
    print("four planes:", label, "K =", K, "e =", e,
          "first-pair survivors:", first_pairs, "t:", sorted(first_ray_parameters),
          "partial profiles passing both pairs:", forks)
```
