```python
from itertools import product
from collections import Counter, defaultdict
import numpy as np

C = range(4)
Q = list(product(C, repeat=4))
D = (0, 1, 3, 4)
H = (2, 5, 6)
F = [tuple(map(int, s)) for s in
     "016 024 046 146 248 357 358 578 0173 1487".split()]
A = tuple(range(9))
B = (9, 10, 8, 11, 12, 13, 14, 15, 2)
R = (0, 2, 11, 9, 8, 3, 16)
P = tuple(range(17, 24))
X = tuple(range(24, 31))
base = [tuple(g[i] for i in f) for g in (A, B) for f in F] + [(0, 3, 16)]

def adjacency(faces):
    n = defaultdict(set)
    incid = Counter()
    for f in faces:
        assert len(set(f)) == len(f)
        for a, b in zip(f, f[1:] + f[:1]):
            n[a].add(b)
            n[b].add(a)
            incid[tuple(sorted((a, b)))] += 1
    return n, incid

def frame(order):
    y = [R[i] for i in order]
    faces = list(base)
    holes = [tuple(g[i] for i in f) for g in (A, B) for f in F[-2:]]
    for i in range(7):
        a, x, b, t = P[i], X[i], P[(i+1)%7], y[i]
        faces.append((y[i-1], a, t))
        if i in D:
            faces.extend([(a, x, t), (x, b, t)])
        else:
            faces.append((a, x, b, t))
            holes.append(faces[-1])
    n, incid = adjacency(faces)
    outer = {tuple(sorted((X[i], P[j%7]))) for i in range(7) for j in (i, i+1)}
    assert set(incid.values()) == {1, 2} and {e for e in incid if incid[e] == 1} == outer
    assert len(n) - len(incid) + len(faces) == 1
    uncovered = set(n).difference(*map(set, holes))
    exp = {5, 6, 13, 14, P[1], P[4], *(X[i] for i in D)}
    k = y.index(16)
    if k in D:
        exp.add(16)
        assert n[16] == {y[k-1], y[(k+1)%7], P[k], P[(k+1)%7], X[k]}
    assert uncovered == exp
    for g in (A, B):
        for v, ns in [(5, (3,7,8)), (6, (0,1,4))]:
            assert n[g[v]] == {g[i] for i in ns}
    for i in D:
        assert n[X[i]] == {P[i], P[(i+1)%7], y[i]}
    for j in (1, 4):
        assert n[P[j]] == {X[j-1], X[j], y[j-1], y[j]}
    return k

# A bit for each (orientation,length): digits 0,1,2,3 mean
# (original,2),(original,3),(rotated by one,2),(rotated by one,3).
path = {}
for w in Q:
    bits = 0
    for d in C:
        v = w[d//2:] + w[:d//2]
        a, x, b, y = v
        for middle in product(C, repeat=1+d%2):
            chain = (x,) + middle + (y,)
            if all(len({p,l,r}) == 3 for p in (a,b) for l,r in zip(chain,chain[1:])):
                bits |= 1 << d
                break
    path[w] = bits
print("guarded path filters, labeled word histogram:", sorted(Counter(path.values()).items()))

# Exact cap relation. The colors at 5 and 6 occur in no uncovered
# neighborhood or hole word and have arbitrary extensions.
caprows = defaultdict(set)
for c0,c1,c2,c3,c4,c7,c8 in product(C, repeat=7):
    if len({c3,c7,c8}) == 3 and len({c0,c1,c4}) == 3:
        caprows[c0,c2,c8,c3].add(((c0,c1,c7,c3),(c1,c4,c8,c7)))
cap = {}
for outer in Q:
    cap[outer] = np.array([
        any((path[u] >> a) & (path[v] >> b) & 1 for u,v in caprows[outer])
        for a,b in product(C, repeat=2)], dtype=bool)

# Each pair of consecutive diagonal cells is a separate factor.
# For fixed rim colors u,v; external ear-neighbor color h when needed;
# and three consecutive poles a,b,c, retain the attainable actual masks
# at the middle pole, indexed separately by pass/fail of the ear star.
W = np.zeros((4,4,3,4,2,4,4), dtype=bool)
maskrows = {}
local_stats = Counter()
for u,v,ear,h in product(C,C,range(3),C):
    if not ear and h:
        continue
    for a,b,c in product(C, repeat=3):
        if len({a,b,u}) != 3 or len({b,c,v}) != 3:
            continue
        masks = [set(), set()]
        for x,z in product(C, repeat=2):
            ok = (ear == 0 or
                  (ear == 1 and len({h,v,a,b,x}) >= 3) or
                  (ear == 2 and len({u,h,b,c,z}) >= 3))
            m = (1<<u) | (1<<v) | (1<<x) | (1<<z)
            masks[int(ok)].add(m)
        maskrows[u,v,ear,h,a,b,c] = masks
        free = bool(masks[1])
        tested = any(m.bit_count() >= 3 for m in masks[1])
        local_stats[free,tested] += 1
        W[u,v,ear,h,0,a,c] |= free
        W[u,v,ear,h,1,a,c] |= tested
print("fixed diagonal-block contexts (ear passes, ear and pole pass):", dict(local_stats))

# Each path cell retains its labeled word before its private x is projected.
cell = np.zeros((4,4,4,4), dtype=bool)  # specification, y, left pole, right pole
for (a,x,b,y), bits in path.items():
    for d in C:
        cell[d,y,a,b] |= bool(bits & (1<<d))

def normal(w):
    names = {}
    return tuple(names.setdefault(v,len(names)) for v in w)
words = [w for w in product(C, repeat=7) if w == normal(w)]
rr = np.array(words, dtype=np.intp)
caps = []
for r in words:
    f = cap[r[0],r[1],r[4],r[5]]
    g = cap[r[3],r[4],r[1],r[2]]
    caps.append((f[:,None] & g[None,:]).ravel())
caps = np.array(caps, dtype=np.int32)
print("rim orbits:", len(words), "cap support range:", (caps.sum(0).min(),caps.sum(0).max()))
best = None
zero_total = 0
for direction,shift in product((1,-1), range(7)):
    order = [(shift+direction*i)%7 for i in range(7)]
    k = frame(order)
    yy = rr[:,order]
    def block(j, test):
        ear = 1 if k == j else 2 if k == j+1 else 0
        h = yy[:,(j-1)%7] if ear == 1 else yy[:,(j+2)%7] if ear == 2 else 0
        return W[yy[:,j], yy[:,j+1], ear, h, test]
    totals = {}
    for test1,test4 in product(range(2), repeat=2):
        if (test1 or test4) and np.array_equal(W[:,:,:,:,0], W[:,:,:,:,1]):
            totals[test1,test4] = totals[0,0]
            continue
        w0,w3 = block(0,test1),block(3,test4)
        cols = []
        for u,v,z in product(C,repeat=3):
            mat = w0 @ cell[u,yy[:,2]] @ w3 @ cell[v,yy[:,5]] @ cell[z,yy[:,6]]
            cols.append(mat.diagonal(axis1=1,axis2=2).any(1))
        totals[test1,test4] = np.array(cols,dtype=np.int32).T
    joint = caps.T @ totals[1,1]
    zeros = np.argwhere(joint == 0)
    zero_total += len(zeros)
    a,b = np.unravel_index(joint.argmin(),joint.shape)
    digits = tuple(map(int,np.unravel_index(a,(4,)*4) + np.unravel_index(b,(4,)*3)))
    key = int(joint[a,b])
    print("direction,shift", direction,shift, "zero/min/max/min-multiplicity",
          len(zeros),key,int(joint.max()),int((joint == key).sum()),
          "first zeros",zeros[:4].tolist(),flush=True)
    if best is None or key < best[0]:
        sets = {t: [words[i] for i in np.flatnonzero(caps[:,a] & v[:,b])]
                for t,v in totals.items()}
        best = key,direction,shift,digits,sets
print("specifications",14*4**7,"zeros",zero_total)
key,direction,shift,digits,sets = best
print("tightest:",key,direction,shift,digits,
      "support sizes", {t:len(s) for t,s in sets.items()},
      "single-pole supports equal?",sets[1,0] == sets[0,1],
      "first joint rim words in R order:",sets[1,1][:8])
```
