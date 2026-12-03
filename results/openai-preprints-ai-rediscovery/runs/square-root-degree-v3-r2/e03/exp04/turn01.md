```python
from itertools import product, combinations
from collections import Counter
from fractions import Fraction as F

def gadget(a, t):
    B = [t[j:j+3] for j in (0, 3, 6)]
    hits = sum(all(v == -a for v in B[i]) and len(set(B[(i+1)%3])) == 2
               for i in range(3))
    assert hits <= 1
    return a * (-1 if hits else 1)

squares = {}
for y in product((1,-1), repeat=8):
    vals = [(a,b,gadget(a,(b,)+y)) for a,b in product((1,-1),repeat=2)]
    squares[y] = tuple(F(sum(f * c(a,b) for a,b,f in vals),4)
                       for c in (lambda a,b:1, lambda a,b:a, lambda a,b:b, lambda a,b:a*b))

print("counts by |m|:", Counter(abs(v[0]) for v in squares.values()))
print("eight singletons:", [sum(v[0]*y[i] for y,v in squares.items())/256 for i in range(8)])
print("old Ep, Eq:", [sum(v[j] for v in squares.values())/256 for j in (1,2)])

# On each square, both 2p and 2q are integral and odd exactly on a 3:1 split.
# A three-coordinate face with odd parity of this indicator obstructs degree <= 2.
for I in combinations(range(8),3):
    rows = []
    for z in product((1,-1),repeat=3):
        y = [1]*8
        for i,v in zip(I,z): y[i] = v
        m = squares[tuple(y)][0]
        rows.append((z,m))
    if sum(abs(m)==F(1,2) for _,m in rows)%2:
        print("witness free coordinates (0-based):",I,"others +1; rows:",rows)
        break
else:
    print("no witness at all-plus base point")

print("squared Cauchy bound if both degrees >=4:", F(3,4)**2 + F(80+84,256)**2)
```
