```python
from itertools import product, combinations
from functools import lru_cache
from collections import defaultdict
from random import Random
import numpy as np

rng = Random(73031)

@lru_cache(None)
def geometry(q):
    pts = [v for v in product(range(q), repeat=5)
           if next((a for a in v if a), 0) == 1]
    h = [sum(1 << j for j, w in enumerate(pts)
             if sum(a*b for a, b in zip(v, w)) % q == 0) for v in pts]
    return pts, h

# A flat is represented by its annihilator in the ambient projective dual.
# Distinct one-point extensions are its covers; first generator = cover label.
def profiles(q, order):
    pts, h = geometry(q)
    hs = [h[i] for i in order]
    start = (1 << len(pts)) - 1
    layer = {start}
    edges = {}
    for depth in range(5):
        nxt = set()
        for f in layer:
            children = {}
            for j, t in enumerate(hs):
                g = f & t
                if g != f and g not in children:
                    children[g] = (j, 1 << j, g)
            edges[f] = tuple(children.values())
            nxt.update(children)
        layer = nxt
    if layer != {0}:
        return {}
    allowed = {0:0, 1:1, 2:2, 4:3, 5:4}
    d = defaultdict(lambda: [0]*5)
    def visit(f, k, prev, asc, base):
        if k == 5:
            d[base][allowed[asc]] += 1
            return
        for j, bit, g in edges[f]:
            v = asc | ((1 << (k-1)) if k and prev < j else 0)
            if v in allowed:
                visit(g, k+1, j, v, base | bit)
    visit(start, 0, -1, 0, 0)
    assert all(v[0] == 1 and m & 1 and m.bit_count() == 5 for m,v in d.items())
    return dict(d)

def zeta(t, n, sign):
    for i in range(n):
        k = 1 << i
        a = t.reshape(-1, 2*k, t.shape[1])
        a[:, k:, :] += sign * a[:, :k, :]

def exhaustive(d,n):
    t = np.zeros((1 << (n-1), 5), dtype=np.int64)
    for m, v in d.items():
        t[m >> 1] = v
    zeta(t,n-1,1)
    a,p,q,r,c = t.T
    t = np.stack((p*r, a*c, (p+q+r)**2),axis=1)
    zeta(t,n-1,-1)
    assert (t >= 0).all()
    return [(2*int(i)+1, *map(int,t[i])) for i in np.flatnonzero(t[:,1])]

@lru_cache(None)
def partners(k):
    subsets = list(combinations(range(k),4))
    masks = [sum(1 << j for j in s) for s in subsets]
    pairs = [(i,j) for i,a in enumerate(masks) for j,b in enumerate(masks)
             if a | b == (1 << k)-1]
    return subsets, pairs

def bucket(d,u):
    bits = []
    m = u ^ 1
    while m:
        v = m & -m
        bits.append(v)
        m ^= v
    subs, pairs = partners(len(bits))
    vals = [d.get(1 | bits[i] | bits[j] | bits[k] | bits[l]) for i,j,k,l in subs]
    p = a = b = 0
    for i,j in pairs:
        s,t = vals[i],vals[j]
        if s and t:
            p += s[1]*t[3]
            a += s[0]*t[4]
            b += (s[1]+s[2]+s[3])*(t[1]+t[2]+t[3])
    return p,a,b

def sampled(d):
    bases = list(d)
    rich = [m for m in bases if d[m][4]]
    if not rich:
        return []
    cold = sorted(bases,key=lambda m:sum(d[m][1:4]))[:max(1,len(bases)//8)]
    hot = sorted(rich,key=lambda m:-d[m][4])[:max(1,len(rich)//8)]
    us = set()
    for _ in range(2200):
        s = rng.choice(rng.choice((rich,hot)))
        t = rng.choice(rng.choice((bases,cold)))
        us.add(s|t)
    return [(u,*bucket(d,u)) for u in us]

stats = defaultdict(lambda:[0,0,0,0])
best = [None,None]

def test(group,q,order):
    d = profiles(q,order)
    if not d:
        return
    n = len(order)
    rows = exhaustive(d,n) if n <= 14 else sampled(d)
    assert all(bucket(d,u) == (p,a,b) for u,p,a,b in rows[:2])
    s = stats[group]
    s[0] += 1
    for u,p,a,b in rows:
        if not a:
            continue
        s[1] += 1
        for j,margin in enumerate((p-a,b-4*a)):
            if margin >= 0:
                continue
            s[2+j] += 1
            key = (n,u.bit_count(),margin)
            if best[j] is None or key < best[j][0]:
                best[j] = (key,group,q,order[:],u,(p,a,b),tuple(map(sum,zip(*d.values()))))

for n in range(6,15):
    for rep in range(9):
        order = sorted(rng.sample(range(31),n))
        test("small binary",2,order)
        rng.shuffle(order)
        test("small binary",2,order)

for q in (2,3):
    pts,_ = geometry(q)
    cases = {"projective":list(range(len(pts))),
             "infinity + affine box": [i for i,v in enumerate(pts)
                                      if not v[0] or 0 in v[1:]]}
    if q == 3:
        cases["quadratic zero/square"] = [i for i,v in enumerate(pts)
                                          if sum(a*a for a in v)%3 != 2]
    for name,ids in cases.items():
        for rep in range(4):
            order = ids[:]
            if rep == 1:
                order.reverse()
            elif rep > 1:
                rng.shuffle(order)
            test((name,q),q,order)

print("Counts: orders, positive-AC buckets checked, strong failures, weak failures")
for k,v in stats.items():
    print(k,v)
for j,row in enumerate(best):
    print(("strong","weak")[j], "smallest failure:",row)
```
