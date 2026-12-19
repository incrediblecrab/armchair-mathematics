```python
from itertools import product
from math import comb
import numpy as np

# Indexed counts, rather than existence masks. All sums fit in int64:
# there are only 2**47 indexed subsets of a target-length sequence.
q, n = 4, 8
unit = np.eye(4, dtype=int)
axes = (1, 2, 3, 4)

def coefficients(a, low):
    tags = [(0,)*4, *map(tuple, unit),
            (-1,-1,1,1) if low else (1,1,1,1)]  # negate low tags
    p = np.zeros((sum(a)+1, q,q,q,q), dtype=np.int64)
    p[0,0,0,0,0] = 1
    s = 0
    for m, tag in zip(a, tags):
        for _ in range(m):
            p[1:s+2] += np.roll(p[:s+1], tag, axes)
            s += 1
    p = p.reshape(s+1, -1)
    assert all(int(row.sum()) == comb(s,t) for t,row in enumerate(p))
    return p

def breakdown(h,l):
    return [[comb(4,z)*int(h[x] @ l[y])
             if 0 <= (x := (3-j)*n-z) < len(h) and 0 <= (y := j*n-z) < len(l)
             else 0 for z in range(5)] for j in range(4)]

control = (7,3,3,3,3,0)
def index_count(a,b):
    return sum(map(sum,breakdown(coefficients(a,False),coefficients(b,True))))
print("control N24:",index_count(control,control))
for low in (False,True):
    totals = []
    for i in range(6):
        a = tuple(x+int(i==k) for k,x in enumerate(control))
        totals.append(index_count(control,a) if low else index_count(a,control))
    print("control + one ordinary term:", "low" if low else "high", totals,flush=True)

# Exact minimum N24 among ALL target-length tables without an 8-zero.
# For these tables each side has at most 22 ordinary terms, so j=0,3
# contribute zero. Both nontrivial j layers exist for every z.
by_sum = {s:[] for s in range(17,23)}
for a in product(range(8),repeat=6):
    if sum(a) in by_sum and sum(x>=4 for x in a)<=1:
        by_sum[sum(a)].append(a)

def side_pool(s,low):
    caps, compact = [], []
    for a in by_sum[s]:
        p = coefficients(a,low)
        if p[8,0] == 0:
            caps.append(a)
            compact.append(np.stack([p[(j if low else 3-j)*8-z]
                                     for j in (1,2) for z in range(5)]))
    return caps,np.array(compact,dtype=np.int64)

best, mult, example = 2**47, 0, None
tested = 0
for s in by_sum:
    aa,h = side_pool(s,False)
    bb,l = side_pool(39-s,True)
    if not aa or not bb:
        continue
    values = np.zeros((len(aa),len(bb)), dtype=np.int64)
    for i in range(10):
        values += comb(4,i%5)*(h[:,i,:] @ l[:,i,:].T)
    tested += values.size
    m = int(values.min())
    if m < best:
        best, mult = m, 0
        u,v = np.argwhere(values==m)[0]
        example = aa[u],bb[v]
    if m == best:
        mult += int((values==m).sum())

print("8-zero-free tables, minimum indexed N24, minimizing tables:",tested,best,mult)
a,b = example
c = breakdown(coefficients(a,False),coefficients(b,True))
assert sum(map(sum,c)) == best and tested == 48851
print("minimizer high, low:",a,b)
print("indexed contributions, rows j=0..3, columns z=0..4:",c)
```
