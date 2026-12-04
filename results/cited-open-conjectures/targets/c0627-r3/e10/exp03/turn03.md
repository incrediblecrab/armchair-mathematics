```python
from itertools import combinations
from collections import Counter
from math import comb
import numpy as np

M = 4096
I = np.arange(M)
def add(x, y):
    return x ^ y ^ ((x & y & 0x555) << 1)
def neg(x):
    return x ^ ((x & 0x555) << 1)

# Any six distinct complementary pairs can be normalized by reflecting cube
# coordinates to put a heavy endpoint at 0, then orienting each remaining
# pair to have sixth coordinate 0. The normalized seed is a homomorphic
# image of this one: e1,...,e5 map to the five chosen endpoints and
# c=(1,...,1) maps to c. These six inputs form a Z/4-basis.
E = [4**i for i in range(6)]
c = sum(E)
a = np.zeros((33, M), dtype=np.int64)
a[0, 0] = 1
for g, m in zip([0] + E[:5], [3,3,3,3,2,2]):
    for v in (g, c-g):
        for _ in range(m):
            a[1:] += a[:-1][:, add(I, neg(v))]
assert all(int(a[k].sum()) == comb(32,k) for k in range(33))
holes = [set(map(int, np.flatnonzero(row == 0))) for row in a]
assert all({neg(x) for x in holes[k]} == holes[32-k] for k in range(33))

# Given 13 additions, take a longest zero-sum subsequence in the quotient
# by the image. Its length j is at least 14-D(quotient). If the image of
# Sigma_(4+j) is the entire image group, this produces an inner zero 28
# by deleting 4+j seed terms and adjoining those j additions.
# Kernel and quotient have equal order. The kernel lies in {x_6=0}.
# The quotient needs at most two generators: the twelve distinct Boolean
# endpoints include 0 and hence span at least four dimensions mod 2.
print("large kernel: j, #holes in layer 4+j (D<=7, hence j>=7)",
      [(j,len(holes[4+j])) for j in range(7,14)])
assert max(len(holes[4+j]) for j in range(7,14)) < 8

# Enumerate all potential order-2 and order-4 kernels, even ones that
# cannot be realized by five distinct nonzero Boolean columns.
invol = [x for x in range(1,1024) if add(x,x)==0]
groups = {"C2": {(0,x) for x in invol}, "C4": set(), "C2^2": set()}
for x in range(1,1024):
    if add(x,x):
        groups["C4"].add(tuple(sorted((0,x,add(x,x),neg(x)))))
for x,y in combinations(invol,2):
    groups["C2^2"].add(tuple(sorted((0,x,y,add(x,y)))))
for typ, kernels in groups.items():
    D = {"C2":2,"C4":4,"C2^2":3}[typ]
    profiles = Counter()
    exceptional = []
    for K in sorted(kernels):
        fail = []
        for j in range(14-D,14):
            h = holes[4+j]
            if any(all(add(v,k) in h for k in K) for v in h):
                fail.append(j)
        profiles[tuple(fail)] += 1
        if fail:
            exceptional.append((K,tuple(fail)))
    print(typ, "kernel count", len(kernels), "bad-j profiles", sorted(profiles.items()),
          "first exceptions", exceptional[:10])

# A size-two kernel from distinct, nonzero, last-coordinate-zero endpoints
# must correspond to a mod-2 relation of Hamming weight >=3.
print("order-two directions producing a missing image target in either critical layer:")
for x in invol:
    if x.bit_count() < 3:
        continue
    bad = {j:sorted(v for v in holes[4+j] if add(v,x) in holes[4+j])
           for j in (12,13)}
    if any(bad.values()):
        print("kernel generator", x, "relation weight", x.bit_count(), "hole fibers", bad)
```
