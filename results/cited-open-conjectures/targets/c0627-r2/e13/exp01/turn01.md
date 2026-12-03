```python
from collections import Counter
from itertools import product, combinations

# Modulo the other t-1 matched differences, translate c to 0 and use
# a-b and b-c as an ordered basis. They are independent since b-c is
# outside W. The only parameter is d-c = delta*(a-b) in this quotient.
def sub(x, y):
    return tuple((i-j) % 3 for i, j in zip(x, y))

def det(x, y):
    return (x[0]*y[1] - x[1]*y[0]) % 3

a, b, c = (1, 1), (0, 1), (0, 0)
for delta in range(3):
    d = (delta, 0)
    ds = (det(sub(a,c), sub(b,d)), det(sub(a,d), sub(b,c)))
    assert any(ds)
    print("augmentation: delta, two determinants =", delta, ds)

# Generate all nonincreasing positive multiplicity vectors of a given
# length and weight, with the specified maximum allowed entry.
def parts(n, weight, cap):
    if n == 0:
        if weight == 0:
            yield ()
        return
    for m in range(min(cap, weight-n+1), (weight+n-1)//n-1, -1):
        for rest in parts(n-1, weight-m, m):
            yield (m,) + rest

ternary = []
for d in range(1, 14):
    for m in parts(d, 25, 5):
        if sum(x//3 for x in m) <= 1:
            ternary.append(m)
print("ternary survivors after equal-triple test:", ternary)
assert min(sum(x//2 for x in m) for m in ternary) >= 10
assert max(m.count(1) for m in ternary) <= 4

# In codimension one, explicitly count indexed seven-term choices in
# every possible nine-term quotient with at most four nonzero terms.
from math import comb
rank4 = {}
for i in range(5):
    for j in range(5-i):
        z = 9-i-j
        count = sum(comb(i,u)*comb(j,v)*comb(z,7-u-v)
                    for u in range(i+1) for v in range(j+1)
                    if (u-v)%3 == 0 and 0 <= 7-u-v <= z)
        rank4[i,j] = count
assert all(rank4.values())
print("rank-four quotient N7, keyed by (#ones,#twos):", rank4)

# Reconstruct the census before presuming which patterns the 141 are.
nine = [m for m in parts(13,85,8) if m[0] == 8]
hist = Counter((sum(x>=6 for x in m), sum(x//3 for x in m)) for m in nine)
assert len(nine) == 270
print("85-term histogram: rows = #heavy; columns = #equal triples")
cols = sorted({p for h,p in hist})
print("columns", cols)
for h in sorted({h for h,p in hist}):
    print(h, [hist[h,p] for p in cols])
print("at most 22 packets:", sum(n for (h,p),n in hist.items() if p<=22))
```
