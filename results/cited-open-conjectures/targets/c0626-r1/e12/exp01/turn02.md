```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import numpy as np
from sympy import Matrix

A = [(0,0),(1,0),(0,1),(4,4)]
V = set(product(range(5), repeat=2))
def add(t):
    return tuple(sum(v[i] for v in t) % 5 for i in (0,1))
def neg(v):
    return tuple(-x % 5 for x in v)
threeA = {add(t) for t in combinations_with_replacement(A,3)}
bad = np.array(sorted(q for q in V if neg(q) not in threeA), dtype=np.int16)
lines = [t for t in combinations(range(1,8),3) if t[0]^t[1]^t[2] == 0]
quads = [set(range(1,8))-set(t) for t in lines]
H = Matrix([[int(j in q) for j in range(1,8)] for q in quads])
I = np.array(H.inv_mod(5)).astype(np.int16)
sites = np.array([5*x+y for x,y in A])
stats = Counter()
failed = []
for head in product(range(6), repeat=2):
    ix = np.array([head+tail for tail in product(range(6),repeat=5)])
    s = I @ bad[ix] % 5
    ds = 2*s % 5
    freq = ((5*ds[:,:,0]+ds[:,:,1])[:,:,None] == sites).sum(axis=1)
    for row in np.flatnonzero((freq>0).sum(axis=1)>=3):
        m, = np.flatnonzero(freq[row]==0)
        p = A[m]
        ss = [tuple(map(int,v)) for v in s[row]]
        # Break one even-label pair at p (the missing binary label is 0).
        # Each site retains >=3 intact pairs, regardless of pair allocation.
        # Either one line of three odd labels or all seven have XOR zero.
        good = {neg(add((add(ss[j-1] for j in L) if False else
                         add([ss[j-1] for j in L]), u)))
                for L in lines for u in threeA}
        good |= {neg(add((add(ss),u))) for u in A}
        impossible = sorted((x,add((p,neg(x)))) for x in V
                            if x not in good and add((p,neg(x))) not in good)
        stats[(len(good),len(impossible))] += 1
        if impossible and len(failed)<3:
            failed.append((ss,p,impossible))
print("patterns by (#working even endpoints, #ordered pairs at missing site with neither working)",sorted(stats.items()))
print("first failures",failed)
```
