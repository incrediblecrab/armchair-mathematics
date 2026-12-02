```python
from itertools import product
from collections import defaultdict

F = list(product(range(3), repeat=2))
choose2 = (1, 2, 1)
shift = [[[(3*((a+j*u) % 3) + (b+j*v) % 3)
           for a, b in F] for j in range(3)] for u, v in F]

def indexed_counts(c):
    rows = [i for i, n in enumerate(c) for _ in range(n)]
    r = len(rows)
    D = 2*r + 1
    # Pack length coefficients in digits wide enough for all 2^(4r) choices.
    width = 4*r + 1
    mask = (1 << width) - 1
    out = []
    for eps in (0, 1):
        for tid, (a, b) in enumerate(F):
            p = [1] + [0]*8
            for i in rows:
                u, v = F[i]
                h = (u*a + v*b + eps*(1+u)) % 3
                q = [0]*9
                for j in range(3):
                    x = (j-h) % 3
                    weight = choose2[x]*choose2[j]
                    bits = width*(x+j) + (weight.bit_length()-1)
                    for s, dest in enumerate(shift[i][j]):
                        q[dest] += p[s] << bits
                p = q
            out.append((p[tid] >> (width*(D-eps))) & mask)
    return out

# Removing three identical rows preserves the Gram matrix. Conversely, for
# fixed (eps,t), restore them with j=(1-h) mod 3 and x=2-j on each.
# This adds length six and checksum zero. Thus repaired reduced seeds cover
# every lift, even when the reduced rank itself is not 1 or 7 mod 9.
by_rank = defaultdict(list)
misses = []
for c in product(range(3), repeat=9):
    r = sum(c)
    if r % 3 != 1:
        continue
    gram = tuple(sum(n*z for n,z in zip(c,col)) % 3 for col in
                 ([u*u for u,v in F], [u*v for u,v in F], [v*v for u,v in F]))
    if gram != (2,0,2):
        continue
    N = indexed_counts(c)
    by_rank[r].append((sum(N), sum(N[:9]), sum(N[9:]), N[9+6], c))
    if not sum(N):
        misses.append(c)

print("row order:", F)
print("r | reduced seeds | N_D=0 | unmarked impossible | marked impossible |",
      "eps=1,t=(2,0) impossible | minimum indexed N_D and attaining c")
for r, vals in sorted(by_rank.items()):
    m = min(vals, key=lambda a: a[0])
    print(r, len(vals), *(sum(a[i] == 0 for a in vals) for i in range(4)), m[0], m[4])
print("unrepaired reduced seeds:", len(misses), misses[:12])
```
