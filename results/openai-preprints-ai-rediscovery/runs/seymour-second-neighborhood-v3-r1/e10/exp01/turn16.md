```python
from itertools import permutations, product, combinations
from collections import Counter
from math import gcd

V = range(4)
perms = list(permutations(V))
pairs = list(combinations(V, 2))

def rename(f, p):
    return tuple(sum(1 << j for j in V if f[p[i]] >> p[j] & 1) for i in V)

def matrix(f):
    rows = []
    for i, out in enumerate(f):
        reached = out
        for k in V:
            if out >> k & 1:
                reached |= f[k]
        rows.append(tuple(2 * (out >> j & 1) - (reached >> j & 1) for j in V))
    return rows

def dual(y, q):
    return all(sum(y[i] * q[i][j] for i in V) <= 0 for j in V)

def strict(x, q):
    return all(sum(a*b for a,b in zip(row,x)) > 0 for row in q)

# Exact classifications with short witnesses; a failure to find either is an
# error, never counted as infeasible. Minimize the maximum coordinate first.
ys = sorted((y for y in product(range(7), repeat=4) if gcd(*y)==1),
            key=lambda y:(max(y),sum(y),y))
xs = sorted((x for x in product(range(1,10), repeat=4) if gcd(*x)==1),
            key=lambda x:(max(x),sum(x),x))

classes = Counter()
for code in product(range(4), repeat=6):
    f = [0]*4
    for (i,j),v in zip(pairs,code):
        if v & 1: f[i] |= 1 << j
        if v & 2: f[j] |= 1 << i
    classes[min(rename(f,p) for p in perms)] += 1

positive = []
exceptional_duals = []
census = Counter()
for f,m in sorted(classes.items()):
    assert len({rename(f,p) for p in perms}) == m
    q = matrix(f)
    x = next((x for x in xs if strict(x,q)), None)
    if x is None:
        y = next((y for y in ys if dual(y,q)), None)
        assert y is not None, f
        census['dual',max(y)] += m
        if max(y)>1: exceptional_duals.append((f,m,y))
    else:
        census['strict',max(x)] += m
        positive.append((f,m,x))
print("Unlabeled classes:",len(classes),"; labeled counts by minimum maximum coefficient:",census)
print("All strict isomorphism classes (row bitmasks, labeled multiplicity, least witness):")
for row in positive: print(*row)
print("All classes requiring a nonbinary dual:")
for row in exceptional_duals: print(*row)

# Check a geometric consequence on the strict classes, without assuming
# that the weights used in the test are the true layer weights.
def recip(f,i,j): return bool(f[i]>>j&1 and f[j]>>i&1)
def triangle(f):
    return any(all(recip(f,i,j) for i,j in combinations(t,2)) for t in combinations(V,3))
for f,m,_ in positive:
    if triangle(f): continue
    (h,) = [h for h in V if all(recip(f,h,j) for j in V if j!=h)]
    leaves=[i for i in V if i!=h]
    assert all(sum(f[i]>>j&1 for j in leaves)==1 for i in leaves)
    # From the three strict leaf inequalities, adding the corresponding
    # rows has to give precisely 3*x_h - sum_{j!=h} x_j > 0.
    q=matrix(f)
    assert [sum(q[i][j] for i in leaves) for j in V]==[3 if j==h else -1 for j in V]
    print("Triangle-free strict template:",f,"center:",h,"forced 3*x_h > sum(other x)")
assert sum(census.values()) == 4096
```
