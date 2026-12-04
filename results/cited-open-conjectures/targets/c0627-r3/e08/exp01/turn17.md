```python
from math import comb
from collections import defaultdict
import numpy as np

# Exhaust an entire family on the side where the proposed packing is
# IMPOSSIBLE. The 44-term core is in the even-last-coordinate hyperplane.
# Append ANY two C4^6 elements. At most two indices cross this parity
# cut, whereas the ordinary basis and the two copies of the double basis
# need at least three disjoint crossings. No lift in this search packs.
U = np.arange(4096, dtype=np.int64)
LO = 0x555

def add(x, y):
    return (x ^ y) ^ (((x & y) & LO) << 1)

def neg(x):
    return x ^ ((x & LO) << 1)

def point(x, last=0):
    return sum(((x >> i) & 1) << (2*i) for i in range(5)) | (last << 10)

def coords(g):
    return tuple((int(g) >> (2*i)) & 3 for i in range(6))

def layers(S):
    dp = np.zeros((29,4096), dtype=np.int64)
    dp[0,0] = 1
    total = 0
    for g in S:
        dp[1:] += dp[:-1,add(U,neg(g))]
        total = add(total,g)
    assert all(int(dp[j].sum()) == comb(len(S),j) for j in range(29))
    return dp,total

core = [point(x, 2*int(x == 0)) for x in range(30)] + [point(x) for x in range(7)]*2
D, T = layers(core)
assert len(core) == 44 and D[4,0] == 0
print("core total", coords(T), "core N4, N28", int(D[4,0]), int(D[28,0]))

# Each unordered appended pair appears once, including the diagonal;
# within its sequence every subsequence is indexed. Compute N18^sigma
# AND N28 independently from different layers for every single extension.
stats = defaultdict(lambda: [0,0,None,None])
byfour = [0,0]
for g in range(4096):
    h = U[g:]
    gh = add(g,h)
    n4 = D[4,0] + D[3,neg(g)] + D[3,neg(h)] + D[2,neg(gh)]
    n18 = D[18,add(T,gh)] + D[17,add(T,g)] + D[17,add(T,h)] + D[16,T]
    n28 = D[28,0] + D[27,neg(g)] + D[27,neg(h)] + D[26,neg(gh)]
    assert np.array_equal(n18,n28)
    thin = ((g >> 10) & 1) + ((h >> 10) & 1)
    for a in range(3):
        for free in (False,True):
            ids = np.flatnonzero((thin == a) & ((n4 == 0) == free))
            if not len(ids):
                continue
            v = n18[ids]
            row = stats[a,free]
            row[0] += len(ids)
            row[1] += int(np.count_nonzero(v == 0))
            i,j = int(ids[np.argmin(v)]),int(ids[np.argmax(v)])
            lo,hi = (int(n18[i]),g,g+i), (int(n18[j]),g,g+j)
            row[2] = lo if row[2] is None else min(row[2],lo)
            row[3] = hi if row[3] is None else max(row[3],hi)
            byfour[free] += len(ids)

assert sum(byfour) == comb(4097,2)
for (a,free),(n,z,lo,hi) in sorted(stats.items()):
    print("outside",a,"four-free",free,"extensions",n,"zero coefficients",z,
          "exact N18^T range",lo[0],hi[0])
best,g,h = min(row[2] for (a,free),row in stats.items() if free)
check,total = layers(core+[g,h])
assert check[4,0] == 0 and check[18,total] == check[28,0] == best
print("all unordered two-term extensions",sum(byfour),"four-free",byfour[1],
      "smallest four-free N18^T",best,
      "appended points",coords(g),coords(h),"total",coords(total))

# Sharp control for the same coefficient computation, not a purported
# counterexample: 27 zeros plus three copies of each of six basis vectors.
sharp = [0]*27 + [1 << (2*i) for i in range(6) for _ in range(3)]
A,V = layers(sharp)
assert len(sharp) == 45 and A[28,0] == 0
vals = A[18,add(V,U)] + A[17,V]
for g in range(4096):
    x = coords(neg(g))
    expected = comb(27,sum(x))
    for j in x:
        expected *= comb(3,j)
    assert vals[g] == expected
print("45-term control N28",int(A[28,0]),"; all 4096 single extensions:",
      "min",int(vals.min()),"max",int(vals.max()),
      "points attaining one",[coords(g) for g in np.flatnonzero(vals == 1)])
```
