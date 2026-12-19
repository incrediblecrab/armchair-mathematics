```python
import itertools
import math
import time
from collections import Counter

import numpy as np

rng = np.random.default_rng(470902)
clock = time.monotonic
start = clock()
labels = np.array([x for x in range(32) if x.bit_count() % 2 == 0], np.uint8)
unit = np.array([0,3,0,3,5,10,17,6,9,24,18,23,12,27,20,15,29,30,29,30], np.uint8)
red = np.array([x.bit_count() != 4 for x in range(32)])
B = 160
rows = np.arange(B)
pentagons = [s for s in itertools.combinations(map(int, labels), 5)
             if all(sum(not red[x ^ y] for y in s) == 2 for x in s)]

def expand(p, h, n):
    stride = n + 1
    ends = np.cumsum(h, axis=1) + stride * rows[:, None]
    points = stride * rows[:, None] + np.arange(n)
    ix = np.searchsorted(ends.ravel(), points, side="right") % p.shape[1]
    return np.take_along_axis(p, ix, axis=1)

def score(w):
    m, n = w.shape
    A = B0 = np.ones((m, n), np.uint8)
    U = V = np.ones((m, n))
    L = np.ones(m, np.uint8)
    mass = np.full(m, 2.0)
    for d in range(1, n):
        r = red[w[:, :-d] ^ w[:, d:]]
        a, b = A[:, :-1], B0[:, 1:]
        u, v = U[:, :-1], V[:, 1:]
        A, B0 = np.maximum(a, (b+1)*r), np.maximum(b, (a+1)*r)
        U, V = u + (32.0*r)*v, v + (32.0*r)*u
        L = np.maximum(L, np.maximum(A[:, -1], B0[:, 0]))
        mass += U[:, -1] + V[:, 0]
    return L, np.log(mass)/math.log(32)

def certificate(w):
    # Coefficient k-1 counts k-vertex embeddings. The radix is larger
    # than all subset counts, so the two generating polynomials are exact.
    w = list(map(int, w))
    n = len(w)
    bits = n + 2
    a = [1]*n
    b = a[:]
    left = right = 1
    for d in range(1, n):
        pairs = [(a[i], b[i+1], red[w[i] ^ w[i+d]]) for i in range(n-d)]
        a = [x+(y << bits) if r else x for x,y,r in pairs]
        b = [y+(x << bits) if r else y for x,y,r in pairs]
        left += a[-1]
        right += b[0]
    L = (max(left, right).bit_length()-1)//bits + 1
    def counts(k):
        return [(v >> (bits*(k-1))) % (1 << bits) for v in (left,right)]
    tri = sum(all(not red[w[i]^w[j]] for i,j in itertools.combinations(s,2))
              for s in itertools.combinations(range(n),3))
    return L, counts(L), counts(L+1), tri

assert certificate(unit) == (10, [5,5], [0,0], 0)

def initialize(mode, n):
    if mode == "split20":
        p = np.stack([rng.permutation(unit) for _ in rows])
        p[:B//3] = unit
    else:
        p = np.stack([np.r_[rng.permutation(labels), rng.permutation(labels)] for _ in rows])
    h = np.zeros(p.shape, np.int16)
    for i in rows:
        k = p.shape[1]
        if i % 5 == 0:
            s = pentagons[rng.integers(len(pentagons))]
            support = [rng.choice(np.flatnonzero(p[i] == x)) for x in s]
        elif i % 5 == 1:
            support = rng.choice(k, min(k,n), replace=False)
        else:
            support = rng.choice(k, rng.integers(6,min(k,n)+1), replace=False)
        h[i,support] = 1
        np.add.at(h[i], rng.choice(support, n-len(support)), 1)
    return p,h

def mutate(p,h,n,mode):
    q, g = p.copy(), h.copy()
    k = p.shape[1]
    span = 16 if mode == "two-pass" else k
    move = rng.integers(16, size=B)
    src = (np.cumsum(h,axis=1) <= rng.integers(n,size=(B,1))).sum(axis=1)
    dst = rng.integers(k,size=B)
    loc = np.where(move % 3 == 0, dst, src)
    j = (loc//span)*span + rng.integers(span,size=B)
    t = np.flatnonzero(move < 8)
    active = (np.cumsum(h,axis=1) <= rng.integers(n,size=(B,1))).sum(axis=1)
    dst = np.where(move < 3,active,dst)
    if mode == "two-pass":
        mate = np.argmax((p == p[rows,src,None]) &
                         ((np.arange(k)[None,:]//16) != (src//16)[:,None]), axis=1)
        dst = np.where(move == 7,mate,dst)
    amt = np.where(move % 4 == 0,h[rows,src],
                   np.where(move % 4 == 1,(h[rows,src]+1)//2,1))
    g[t,src[t]] -= amt[t]
    g[t,dst[t]] += amt[t]
    t = np.flatnonzero((move >= 8) & (move < 12))
    q[t,loc[t]], q[t,j[t]] = p[t,j[t]], p[t,loc[t]]
    z = t[move[t] == 11]
    g[z,loc[z]], g[z,j[z]] = h[z,j[z]], h[z,loc[z]]
    t = np.flatnonzero((move >= 12) & (move < 15))
    x = np.arange(k)[None,:]
    lo, hi = np.minimum(loc[t],j[t])[:,None], np.maximum(loc[t],j[t])[:,None]
    rev = np.where(move[t,None] == 12,lo+hi-x,
                   np.where(move[t,None] == 13,np.where(x == hi,lo,x+1),
                            np.where(x == lo,hi,x-1)))
    ix = np.where((lo <= x) & (x <= hi),rev,x)
    q[t] = p[t[:,None],ix]
    g[t] = h[t[:,None],ix]
    t = np.flatnonzero(move == 15)
    a, b = p[t,loc[t],None], p[t,j[t],None]
    if mode == "two-pass":
        q[t] = np.where(p[t] == a,b,np.where(p[t] == b,a,p[t]))
    else:
        q[t,loc[t]], q[t,j[t]] = p[t,j[t]], p[t,loc[t]]
    return q,g

def runs(w):
    return [(int(x),len(list(g))) for x,g in itertools.groupby(w)]

def search(mode,n,end):
    pool = {}
    hist = Counter()
    ev = epochs = 0
    winner = None
    def retain(p,h,w,l,s):
        for i in np.lexsort((s,l))[:8]:
            v = bytes(w[i])
            key = min(v,v[::-1])
            pool[key] = (int(l[i]),float(s[i]),p[i].copy(),h[i].copy())
        if len(pool) > 40:
            for key in sorted(pool,key=lambda key:pool[key][:2])[25:]:
                del pool[key]
    while clock() < end or not pool:
        p,h = initialize(mode,n)
        if pool:
            keys = sorted(pool,key=lambda key:pool[key][:2])[:16]
            for i in range(B//2):
                _,_,p[i],h[i] = pool[keys[rng.integers(len(keys))]]
            for _ in range(5):
                q,g = mutate(p,h,n,mode)
                p[:B//2],h[:B//2] = q[:B//2],g[:B//2]
        w = expand(p,h,n)
        l,s = score(w)
        retain(p,h,w,l,s)
        ev += B
        for step in range(540):
            q,g = mutate(p,h,n,mode)
            z = expand(q,g,n)
            ll,ss = score(z)
            ev += B
            if (2*n+1) >= 5*int(ll.min()):
                i = int(ll.argmin())
                winner = list(map(int,z[i]))
                break
            if step % 25 == 0:
                retain(q,g,z,ll,ss)
            temp = (.44*(.009/.44)**(step/539))*np.tile([.5,.85,1.3,2],B//4)
            take = (.35*(ll.astype(float)-l)+ss-s) <= -temp*np.log(np.maximum(rng.random(B),1e-300))
            p[take],h[take],w[take],l[take],s[take] = q[take],g[take],z[take],ll[take],ss[take]
            if step % 10 == 0 and clock() >= end:
                break
        retain(p,h,w,l,s)
        hist.update(map(int,l))
        epochs += 1
        if winner is not None:
            break
    if winner is None:
        key = min(pool,key=lambda key:pool[key][:2])
        winner = list(key)
    L,c,d,tri = certificate(winner)
    assert tri == 0 and d == [0,0]
    print(mode,"N",n,"evaluations",ev,"epochs",epochs,"best L",L,
          "margin",2*n+1-5*L,"coeffs",c,d,"blue triangles",tri,
          "runs",runs(winner),"end histogram",sorted(hist.items()),flush=True)
    return 2*n+1 >= 5*L

jobs = [(mode,n) for n in (20,22,25,27,30,32) for mode in ("split20","two-pass")]
for j,(mode,n) in enumerate(jobs):
    end = start+(j+1)*244/len(jobs)
    if search(mode,n,end):
        break
```
