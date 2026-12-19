```python
from itertools import product
from math import comb

# Check whether one fixed margin pair, r=c=(32,32,32), certifies
# every matrix left by the 32-term pruning, including all deficit placements.
cells = tuple(product(range(3), repeat=2))
classes = [[(i,j) for i,j in cells if (i == 2, j == 2) == color]
           for color in product((False, True), repeat=2)]
subsets = [tuple(i for i in range(3) if mask >> i & 1) for mask in range(1,8)]
worst = {}
patterns = 0
for H in product(*classes):
    U = {p: 31 if p in H else 15 for p in cells}
    deficit = sum(U.values()) - 188
    assert deficit == 11
    patterns += 1
    for I,J in product(subsets, repeat=2):
        # The entire deficit can be put in any one cell of this cut.
        min_capacity = sum(U[i,j] for i,j in product(I,J)) - deficit
        demand = 32*(len(I) + len(J)) - 96
        key = len(I),len(J)
        slack = min_capacity - demand
        worst[key] = min(worst.get(key, slack), slack)
assert min(worst.values()) >= 0
print("capacity matrices covered by the fixed margins:", patterns * comb(19,8))
print("exact minimum cut slack, indexed by |I|,|J|:")
for i in range(1,4):
    print([worst[i,j] for j in range(1,4)])

# Independently expand the indexed coefficient for the canonical grid's
# sharpness example: z copies of 0, and 31,15,31,15 copies of the four
# respective coordinate unit vectors in C32 x C16 x C32 x C16.
orders = (32,16,32,16)
def coefficient(z):
    total = 0
    for t in product(*(range(n) for n in orders)):
        h = 96 - sum(t)
        if not (0 <= h <= z) or any(x % n for x,n in zip(t,orders)):
            continue
        ways = comb(z,h)
        for x,n in zip(t,orders):
            ways *= comb(n-1,x)
        total += ways
    return total
for z in (95,96):
    print("length", z+92, "indexed N_96 =", coefficient(z))
```
