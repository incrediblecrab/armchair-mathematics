```python
from math import comb
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np

def L(a, r):
    return sum(comb(a, j) for j in range(r + 1))

@lru_cache(None)
def products(p, q):
    return tuple(L(p + 2*i, i) * L(q + 8 - 2*i, 4-i) for i in range(5))

masks = np.arange(256)
pref = np.array([[(w & ((1 << k)-1)).bit_count() for k in range(9)]
                 for w in range(256)], dtype=np.int16)
D = np.maximum.reduce([pref[:, k, None] + pref[None, :, k] - k for k in range(9)])
size = pref[:, 8]
T = [(u, w, c) for u in range(5) for c in range(5-u) for w in range(256)
     if D[w, w] >= max(2*u, 2*c + 2*size[w] - 8)]
u, w, c = np.array(T).T
ok = ((D[w[:, None], w] >= u[:, None]+u) &
      (D[w[:, None], w] >= (c+size[w])[:, None]+c+size[w]-8))
assert ok.diagonal().all() and np.array_equal(ok, ok.T)
anchors = np.flatnonzero(u+c == 4)
assert len(anchors) == 5
for i in anchors:
    a, mask, b = T[i]
    assert mask == (1 << (2*a))-1
    assert np.array_equal(ok[i], (pref[w, 2*a] >= a+u) & (size[w]-pref[w, 2*a] <= b-c))
print("type multiplicities:", sorted(Counter((a,b) for a,_,b in T).items()))
print("anchor (u,mask,c), closed-neighborhood size:", [(T[i], int(ok[i].sum())) for i in anchors])

R = np.flatnonzero(u+c < 4)
bad = ~ok[np.ix_(R, R)]
def bits(row):
    return int.from_bytes(np.packbits(row, bitorder='little').tobytes(), 'little')
twins = defaultdict(list)
for i, row in enumerate(bad):
    twins[bits(row)].append(i)
groups = list(twins.values())
rep = [g[0] for g in groups]
C = list(map(bits, bad[np.ix_(rep, rep)]))
N = len(C)
full = (1 << N)-1
def ids(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def components(s):
    while s:
        b = s & -s
        todo = cc = b
        while todo:
            near = 0
            for i in ids(todo):
                near |= C[i]
            todo = near & s & ~cc
            cc |= todo
        yield cc
        s ^= cc
print("residual original/quotient vertices, quotient conflict edges, component sizes:",
      len(R), N, sum(m.bit_count() for m in C)//2, Counter(s.bit_count() for s in components(full)))

mon = [(a,b) for a in range(4) for b in range(4-a)]
coef = [Counter((T[R[i]][0], T[R[i]][2]) for i in g) for g in groups]
@lru_cache(None)
def weights(p, q):
    v = {(a,b):comb(p,a)*comb(q,b) for a,b in mon}
    return tuple(sum(v[k]*n for k,n in d.items()) for d in coef)

# Every color class consists of pairwise conflicting vertices. A clique
# of compatible types can collect at most the largest group weight per class.
def partition(order):
    bins, common = [], []
    for i in order:
        bit = 1 << i
        for j, mask in enumerate(common):
            if bit & mask:
                bins[j].append(i)
                common[j] &= C[i]
                break
        else:
            bins.append([i])
            common.append(C[i])
    assert all(all((C[i] >> j) & 1 for k,i in enumerate(B) for j in B[:k]) for B in bins)
    return tuple(tuple(b) for b in bins)

samples = [(1,1),(1,4),(2,2),(2,3),(2,8),(3,5),(5,20),(10,15),(10,40),(20,80)]
partitions = set()
degree = [m.bit_count() for m in C]
for p,q in samples:
    wt = weights(p,q)
    for sign in (-1,1):
        for key in (lambda i:(-wt[i],sign*degree[i],i),
                    lambda i:(sign*degree[i],-wt[i],i)):
            partitions.add(partition(sorted(range(N),key=key)))
print("verified color covers:", len(partitions))
@lru_cache(None)
def bound(p,q):
    wt = weights(p,q)
    return min(sum(max(wt[i] for i in B) for B in part) for part in partitions)
for p,q in samples:
    print("sample p,q, best-product, residual-total, residual-color-bound:",
          p,q,max(products(p,q)),sum(weights(p,q)),bound(p,q))

cut = Counter()
unresolved = []
def visit(x,X,y,Y):
    if x > Y:
        return
    X, y = min(X,Y), max(y,x)
    target = max(products(x,y))
    if sum(weights(X,Y)) <= target:
        cut["total"] += 1
        return
    if bound(X,Y) <= target:
        cut["color"] += 1
        return
    if x == X and y == Y:
        unresolved.append((x,y))
    elif X-x > Y-y:
        m = (x+X)//2
        visit(x,m,y,Y)
        visit(m+1,X,y,Y)
    else:
        m = (y+Y)//2
        visit(x,X,y,m)
        visit(x,X,m+1,Y)
visit(1,8192,1,8192)
print("pruned rectangles:", dict(cut), "unresolved pairs:", len(unresolved))
if unresolved:
    print("unresolved ranges:", tuple((min(z),max(z)) for z in zip(*unresolved)))
    print("first unresolved:", sorted(unresolved)[:40])
    print("unresolved on 2q=3p and q=4p:", sum(2*q==3*p for p,q in unresolved),
          sum(q==4*p for p,q in unresolved))

v = [L(q+8,4)-256*L(2*q,3) for q in range(8193,8198)]
diff = []
while v:
    diff.append(v[0])
    v = [b-a for a,b in zip(v,v[1:])]
assert all(x>0 for x in diff)
print("tail margin, Newton coefficients at q=8193:", diff)
```
