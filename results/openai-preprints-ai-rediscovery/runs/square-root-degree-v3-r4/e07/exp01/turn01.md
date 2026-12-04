```python
from collections import defaultdict, Counter
from itertools import combinations
from math import comb

# x_i=1 is a head (+ sign); coefficients are of the 0/1 acceptance polynomial.
masks = [[s for s in range(16) if s.bit_count() == j] for j in range(5)]
four = defaultdict(set)
n4 = 0
for table in range(1 << 16):
    c = [(table >> i) & 1 for i in range(16)]
    for bit in (1, 2, 4, 8):
        for i in range(16):
            if bit & i:
                c[i] -= c[i ^ bit]
    if c[15]:
        continue
    n4 += 1
    top = tuple(c[s] for s in masks[3])
    quad = tuple(c[s] for s in masks[2])
    profile = tuple(sum(c[s] for s in masks[j]) for j in range(4))
    four[top].add((quad, profile))

def glue(a, b):
    # q_(a,b)=(1-p)a+pb; shared top tensor cancels the quartic.
    assert a[3] == b[3]
    return (a[0],) + tuple(a[j] + b[j-1] - a[j-1] for j in range(1,4))

five = defaultdict(set)
for top, rows in four.items():
    for A, a in rows:
        for B, b in rows:
            key = top + tuple(y-x for x,y in zip(A,B))
            five[key].add(glue(a,b))

profiles = {glue(a,b) for rows in five.values() for a in rows for b in rows}
def degree(q):
    return max((i for i,c in enumerate(q) if c), default=0)

print("4-bit tables, reduced rows, keys:", n4, sum(map(len,four.values())), len(four))
print("5-bit reduced rows, keys:", sum(map(len,five.values())), len(five))
print("6-bit distinct profiles by diagonal degree:", sorted(Counter(map(degree,profiles)).items()))
print("cubic linear range:", min(q[1] for q in profiles), max(q[1] for q in profiles))
balanced = sorted(q for q in profiles if sum(c * 2**(3-i) for i,c in enumerate(q)) == 4)
print("balanced profiles:", len(balanced), "largest absolute derivative:",
      max(abs(4*q[1]+4*q[2]+3*q[3]) for q in balanced), "/4")
```
