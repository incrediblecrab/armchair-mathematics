```python
from collections import Counter
from itertools import product
from math import comb, prod

r, s, h = 6, 12, 2
n = 27
D = 1 + 2*r + 8*s + 26
k = 2*h + 1
m = n*k
assert m == D == 135

# Each 27 identical added terms form a zero-sum block, independently of u.
hist = Counter()
for a in range(m+1):
    for b in range(m-a+1):
        for c in range(m-a-b+1):
            d = m-a-b-c
            hist[sum(x//n for x in (a,b,c,d))] += 1
assert sum(hist.values()) == comb(m+3, 3)
print("capacity quadruples by guaranteed disjoint 27-blocks:", sorted(hist.items()))

# Lemma 2.1: any chosen D+26 remaining terms yield a zero sum of
# multiplier j in 1..5. Branch on every possible j, not a random choice.
leaves = Counter()
def explore(blocks):
    reachable = 1
    for j in blocks:
        reachable |= reachable << j
    if (reachable >> k) & 1:
        leaves["target reached", len(blocks)] += 1
    elif 2*m-1 - n*sum(blocks) < D+n-1:
        leaves["stuck", len(blocks)] += 1
    else:
        for j in range(1, (D+n-1)//n + 1):
            explore(blocks + (j,))
explore((1,) * min(hist))
print("exhaustive extraction outcomes:", sorted(leaves.items()))

# Independent direct residue test on an explicit minimum-block pilot.
B = (26,26,34,49)
o = (3,9,27,27)
w = (9,3,1,1)
rows3 = [(1,0,1,1),(1,1,0,2),(2,1,1,0)] * 2
rows9 = [(3,1,4,0),(6,2,1,5),(0,1,3,7),(3,4,0,2)] * 3
assert sum(B) == m and sum(b//n for b in B) == min(hist)
assert all(row[j]*o[j] % q == 0 for q,rows in [(3,rows3),(9,rows9)]
           for row in rows for j in range(4))
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
weights = [[comb(b,a) for a in range(b+1)] for b in B]
payable = vectors = indexed = tested = 0
first = None
for rho in product(*(range(v) for v in o)):
    if any(t>b for t,b in zip(rho,B)):
        continue
    tested += 1
    xs = [(-dot(rho,row)) % 3 for row in rows3]
    ys = [(-dot(rho,row)) % 9 for row in rows9]
    X, Y = sum(xs), sum(ys)
    c = (-9*X - 3*Y - dot(w,rho)) % 27
    need = m-X-Y-c-sum(rho)
    caps = [(b-t)//v for b,t,v in zip(B,rho,o)]
    rem = need
    if rem >= 0:
        for v,cap in reversed(list(zip(o,caps))):
            rem -= v*min(rem//v,cap)
    greedy = (rem == 0)
    count = ways = 0
    for p0,p1,p2 in product(*(range(cap+1) for cap in caps[:3])):
        rest = need - 3*p0 - 9*p1 - 27*p2
        if rest < 0 or rest % 27 or rest//27 > caps[3]:
            continue
        a = tuple(t+v*p for t,v,p in zip(rho,o,(p0,p1,p2,rest//27)))
        count += 1
        ways += prod(weights[j][a[j]] for j in range(4))
        if first is None:
            first = (xs,ys,c,a)
    assert greedy == (count > 0)
    payable += greedy
    vectors += count
    indexed += ways * comb(26,c) * prod(comb(2,x) for x in xs) * prod(comb(8,y) for y in ys)
print("B, tested residues, payable residues, count vectors, indexed N_135:",
      B, tested, payable, vectors, indexed)
print("first witness (order-3 basis counts, order-9 basis counts, flat count, added counts):", first)
```
