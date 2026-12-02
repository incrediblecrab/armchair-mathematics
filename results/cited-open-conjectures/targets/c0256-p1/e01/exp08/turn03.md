```python
from itertools import product
from functools import lru_cache

# Average the local inequality over r of 2-adic valuation 0 or 2.
# Each row except 0 and 16 occurs exactly twice.
edges = [(r, 2*r % 32, 3*r % 32) for r in range(32)
         if r % 2 or r % 8 == 4]
multiplicity = [sum(e.count(i) for e in edges) for i in range(32)]
assert len(edges) == 20
assert multiplicity == [0 if i in (0, 16) else 2 for i in range(32)]

def cube_mask(n, x, y, z):
    return sum(1 << t for t in {x, y, z, (x+y)%n, (x+z)%n,
                                (y+z)%n, (x+y+z)%n})

# At H=8 the two remaining rows form the subgroup Z_16.
sub_cubes = {cube_mask(16, x, y, z) for x in range(16)
             for y in range(x, 16) for z in range(y, 16)}
submax = max(s.bit_count() for s in range(0, 1 << 16, 2)
             if all(s & c != c for c in sub_cubes))
print("H=8: exact subgroup maximum, resulting upper bound, target:",
      submax, 10*15 + submax, 160)
for H, local in [(16, 27), (32, 3*22-7), (64, 3*43-14), (128, 3*86-29)]:
    cap = (2*H+2)//3
    print("H, averaged bound with row 0 empty/populated, target:",
          H, 10*local+cap, 10*local+2*cap, 20*H)

def small_height(H):
    n, target = 32*H, 20*H
    short = sorted({c for x in range(1, n) for y in range(1, n)
                    if not ((c := cube_mask(n, x, x, y)) & 1)},
                   key=lambda c: (c.bit_count(), c))

    def any_cube(s):
        xs = [i for i in range(1, n) if (s >> i) & 1]
        rot = [((s >> i) | (s << (n-i))) & ((1 << n)-1) for i in range(n)]
        for j, x in enumerate(xs):
            for y in xs[j:]:
                t = (x+y) % n
                if (s >> t) & 1:
                    zs = s & rot[x] & rot[y] & rot[t]
                    if zs:
                        return cube_mask(n, x, y, (zs & -zs).bit_length()-1)
        return 0

    branches = 0
    @lru_cache(maxsize=50000)
    def above_target(s):
        nonlocal branches
        need = s.bit_count()-target
        if need <= 0:
            return 0
        remaining, first = s, 0
        for c in short:
            if remaining & c == c:
                first = first or c
                remaining ^= c
                need -= 1
                if not need:
                    return 0
        first = first or any_cube(s)
        if not first:
            return s
        branches += 1
        while first:
            bit = first & -first
            first ^= bit
            answer = above_target(s ^ bit)
            if answer:
                return answer
        return 0

    def bit_sums(v, mod):
        q = [0]
        for x in v:
            q += [(t+x) % mod for t in q]
        return q

    # Multiplication by 1+32k sends h to h+kr mod H since H divides 32.
    # Therefore the first bit shift can be normalized to zero. Full cutoff
    # H contains every smaller cutoff; permit even arbitrary point deletions.
    profiles = [[[sum(1 << (r+32*((d+h)%H)) for h in range(H)
                      if (h+w)%3) for w in range(3)] for d in range(H)]
                for r in range(32)]
    weights = [(w, bit_sums(w, 3)) for w in product(range(3), repeat=5)]
    tested = above = max_size = 0
    for ds in product(range(H), repeat=4):
        shifts = (0,)+ds
        D = bit_sums(shifts, H)
        rows = [p[d] for p,d in zip(profiles,D)]
        for w, W in weights:
            s = sum(p[j] for p,j in zip(rows,W))
            tested += 1
            max_size = max(max_size,s.bit_count())
            if s.bit_count() > target:
                above += 1
                result = above_target(s)
                if result:
                    print("CUBE-FREE SUBSET:", n, shifts, w,
                          [x for x in range(n) if (result >> x) & 1])
                    return
    print("n, normalized tuples, above-target full sets (with multiplicity),"
          " maximum full size, branches, cube-free subsets above target:",
          n, tested, above, max_size, branches, 0)

for H in (1,2,4):
    small_height(H)
```
