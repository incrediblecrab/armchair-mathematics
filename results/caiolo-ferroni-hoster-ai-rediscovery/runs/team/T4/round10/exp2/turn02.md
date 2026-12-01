```python
from itertools import combinations_with_replacement, product
from math import comb, prod
from fractions import Fraction

def labeled_chow(m):
    slots = [(0, 1, 2)]*m[0] + [(2, 3, 4)]*m[1] + [(4, 5, 0)]*m[2] + [(0,), (2,), (4,)]
    n = len(slots)
    top = (1 << n) - 1
    free = [sum(1 << t for t in range(64) if not t & (1 << j)) for j in range(6)]
    layers = [sum(1 << t for t in range(64) if t.bit_count() == d) for d in range(7)]
    reach = [1] * (top + 1)
    rank = bytearray(top + 1)
    for e, neighbors in enumerate(slots):
        bit = 1 << e
        for s in range(bit):
            old = reach[s]
            new = old
            for j in neighbors:
                new |= (old & free[j]) << (1 << j)
            reach[bit | s] = new
            d = rank[s]
            rank[bit | s] = d + int(d < 6 and bool(new & layers[d+1]))
    del reach
    assert rank[top] == 6

    aug = {0: (1,)}
    counts = [1] + [0]*6
    for s in range(1, top+1):
        d = rank[s]
        missing = top ^ s
        while missing:
            bit = missing & -missing
            if rank[s | bit] == d:
                break
            missing ^= bit
        if missing:
            continue
        counts[d] += 1
        byrank = [[0]*(j+1) for j in range(d)]
        y = s
        while y:
            y = (y-1) & s
            if y in aug:
                acc = byrank[rank[y]]
                for i, v in enumerate(aug[y]):
                    acc[i] += v
        f = [0]*(d+1)
        for j, acc in enumerate(byrank):
            gap = d-j
            sign = (-1)**(gap+1)
            for i, v in enumerate(acc):
                for k in range(gap+1):
                    f[i+k] += sign*v
        aug[s] = tuple(f)
    h = list(aug[top])
    for j, acc in enumerate(byrank):
        for i, v in enumerate(acc):
            h[i+6-j] += (-1)**(6-j)*v
    assert h.pop() == 0 and h == h[::-1]
    a = h[0]
    b = h[1]-5*a
    return (a, b, h[2]-10*a-3*b), tuple(h), counts

grid = {}
for m in combinations_with_replacement(range(3, 6), 3):
    grid[m], h, counts = labeled_chow(m)
    print("labeled flats + Props 4.6-4.7:", m, grid[m])
    if m == (3,3,3):
        print("base labeled flat counts and H*:", counts, h)

indices = list(product(range(3), repeat=3))
D = {}
for i in indices:
    D[i] = tuple(sum((-1)**(sum(i)-sum(j))*prod(comb(k,l) for k,l in zip(i,j))
                     *grid[tuple(sorted(3+l for l in j))][s]
                     for j in product(*(range(k+1) for k in i))) for s in range(3))
m = (3,4,6)
g, h, _ = labeled_chow(m)
assert g == tuple(sum(prod(comb(b-3,k) for b,k in zip(m,i))*D[i][s]
                      for i in indices) for s in range(3))
print("off-grid labeled check:", m, h)

for i in combinations_with_replacement(range(3),3):
    a,b,c = D[i]
    L = 43*b-559*a-13*c
    print("Newton index, gamma, sharp separation certificate coefficient:", i,D[i],L)
    assert L >= 0
assert 43*D[0,0,0][1] - 559*D[0,0,0][0] - 13*D[0,0,0][2] > 0
a,b,c = D[0,0,0]
print("base g1^2/(4*g0*g2):", Fraction(b*b,4*a*c))
lead = tuple(sum(Fraction(D[i][j],prod(2 if k==2 else 1 for k in i))
                 for i in indices if sum(i)==5) for j in range(3))
assert D[2,2,2] == (0,0,0)
print("balanced ray degree-5 gamma coefficients:", lead)
a,b,c = lead
print("limiting g1^2/(4*g0*g2):", b*b/(4*a*c))
```
