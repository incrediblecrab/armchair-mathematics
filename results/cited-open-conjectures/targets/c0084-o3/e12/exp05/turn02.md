```python
import numpy as np
from collections import Counter
from functools import lru_cache

# Ambient coordinates are the four simple-coroot pairings of v*rho.
# Left multiplication changes these coordinates; rho has all pairings 1.
def left(V, s):
    Z = V.copy()
    u = V[:, s]
    if s == 1:                       # b is the center
        for j in (0, 2, 3):
            Z[:, j] += u
    else:
        Z[:, 1] += 2*u
    Z[:, s] = -u
    return Z

def rows(V):
    V = np.ascontiguousarray(V)
    return V.view(np.dtype((np.void, V.itemsize * V.shape[1]))).ravel()

def prepend_interval(V, word):
    for ch in reversed(word):
        s = 'abcd'.index(ch)
        if V.dtype == np.int32 and np.max(np.abs(V)) >= (1 << 27):
            V = V.astype(np.int64)
        # Descending products are already in the current lower ideal.
        moved = left(V[V[:,s] > 0], s)
        V = np.unique(np.concatenate((rows(V), rows(moved)))).view(V.dtype).reshape(-1,4)
    return V

# Write v=h*x0 by stripping intrinsic left descents from v. The coroot
# pairing for r=cdbdc is B+2C+2D. A base-three code records h, not x0.
def factor(V, L):
    Z = V.copy()
    if Z.dtype == np.int32 and np.max(np.abs(Z)) >= (1 << 27):
        Z = Z.astype(np.int64)
    code = np.ones(len(Z), dtype=np.int64)
    for k in range(L+1):
        a,b,c,d = Z.T
        p = b + 2*c + 2*d
        mb = b < 0
        ma = (~mb) & (a < 0)
        mr = (~mb) & (~ma) & (p < 0)
        if not (mb.any() or ma.any() or mr.any()):
            return Z,code
        assert k < L
        for i,m,s in ((0,mb,1), (1,ma,0)):
            Z[m] = left(Z[m],s)
            code[m] = 3*code[m]+i
        t = p[mr]
        Z[mr,0] += t
        Z[mr,1] += 2*t
        Z[mr,2] -= t
        Z[mr,3] -= t
        code[mr] = 3*code[mr]+2
    raise AssertionError

def ambient_word(row):
    Z = row.reshape(1,4).copy()
    out = ''
    while np.any(Z < 0):
        s = int(np.flatnonzero(Z[0] < 0)[0])
        out += 'abcd'[s]
        Z = left(Z,s)
    assert (Z == 1).all()
    return out or 'e'

# Intrinsic faithful coordinates for h^{-1}*rho in b,a,r order.
e = (1,1,1)
names = 'bar'
@lru_cache(None)
def step(g,s):
    b,a,r = g
    if s == 0: return (-b,a+b,r+2*b)
    if s == 1: return (b+2*a,-a,r+2*a)
    return (b+2*r,a+r,-r)

@lru_cache(None)
def word(g):
    if g == e: return ()
    s = next(i for i,t in enumerate(g) if t < 0)
    return word(step(g,s)) + (s,)

def show(g):
    return ''.join(names[s] for s in word(g)) or 'e'

@lru_cache(None)
def down(g):
    if g == e: return ()
    s = word(g)[-1]
    p = step(g,s)
    D = tuple(step(x,s) for x in down(p)) + (p,)
    assert len(set(D)) == len(word(g)) and all(len(word(x)) < len(D) for x in D)
    return D

@lru_cache(None)
def covers(g):
    return tuple(x for x in down(g) if len(word(x))+1 == len(word(g)))

def decode(c):
    w = []
    while c != 1:
        c,s = divmod(c,3)
        w.append(s)
    g = e
    for s in reversed(w):
        assert g[s] > 0
        g = step(g,s)
    return g

def test(tops):
    stats,rises,lengths = Counter(),Counter(),Counter()
    example = None
    for w,source in tops.items():
        I = {e}
        for s in word(w):
            I |= {step(x,s) for x in I}
        L = len(word(w))
        lengths[L] += 1
        deg = {x:len(word(x)) for x in I}
        for y in I:
            for x in down(y):
                deg[x] += 1
        assert min(deg.values()) == deg[w] == L
        P = {x for x in I if deg[x] > L}
        reaches = P.copy()
        detector = {}
        for y in sorted(I,key=lambda y:-len(word(y))):
            if y in P:
                for x in down(y):
                    detector[x] = y
            if y in reaches:
                reaches.update(covers(y))
        B = reaches-P
        stats.update(tops=1,pairs=len(I),zeros=len(I)-len(P),
                     positive_tops=bool(P),tops_with_B=bool(B),zeros_below_positive=len(B))
        for x in B:
            if x not in detector:
                stats['undetected'] += 1
                continue
            z = detector[x]
            rise = len(word(z))-len(word(x))
            rises[rise] += 1
            if example is None or example['rise'] < rise:
                example = dict(source=source,w=show(w),x=show(x),z=show(z),rise=rise,
                               lengths=(L,len(word(x)),len(word(z))),
                               degrees=(deg[x],deg[z]),size=len(I))
        for y in B.intersection(detector):
            for x in covers(y):
                if x not in P and x not in detector:
                    stats['U_to_D'] += 1
                    if stats['U_to_D'] == 1:
                        z = detector[y]
                        print('FAILURE',dict(source=source,w=show(w),x=show(x),y=show(y),
                              z=show(z),degrees=[deg[t] for t in (x,y,z)],L=L,size=len(I),
                              all_up=sorted((show(v),deg[v]) for v in I if x in down(v))),
                              flush=True)
    assert bool(stats['undetected']) == bool(stats['U_to_D'])
    return (dict(stats),sorted(lengths.items()),sorted(rises.items()),example)

def extract(V,n):
    L = 8*n+3
    Z,C = factor(V,L)
    mins,ci = np.unique(rows(Z),return_inverse=True)
    mins = mins.view(Z.dtype).reshape(-1,4)
    ci = ci.ravel()
    del Z
    codes,hi = np.unique(C,return_inverse=True)
    hi = hi.ravel()
    hs = [decode(int(c)) for c in codes]
    idx = {h:i for i,h in enumerate(hs)}
    assert len(idx) == len(hs)
    m = len(mins)
    pairs = np.sort(hi.astype(np.int64)*m+ci)
    assert np.all(pairs[1:] != pairs[:-1])
    offset = np.r_[0,np.cumsum(np.bincount(hi))]
    maximal = np.ones(len(pairs),dtype=bool)
    # Rows for h list exactly those ambient coset minima whose slice contains h.
    # Mark its intrinsic lower covers nonmaximal in those same cosets only.
    for i,h in enumerate(hs):
        cs = pairs[offset[i]:offset[i+1]]-i*m
        for x in covers(h):
            j = idx[x]
            targets = j*m+cs
            k = offset[j]+np.searchsorted(pairs[offset[j]:offset[j+1]],targets)
            assert np.array_equal(pairs[k],targets)
            maximal[k] = False
    kept = pairs[maximal]
    mc = np.bincount(kept % m,minlength=m)
    assert mc.min() >= 1
    ids,first = np.unique(kept//m,return_index=True)
    tops = {hs[i]:(n,ambient_word(mins[kept[f]%m])) for i,f in zip(ids,first)}
    print('n',n,'ambient interval',len(V),'slices',m,'intrinsic union size',len(hs),
          'slices by #maxima',sorted(Counter(map(int,mc)).items()),
          'distinct tops',len(tops),flush=True)
    return tops

V = prepend_interval(np.ones((1,4),dtype=np.int32),'bab')
alltops = {}
for n in range(1,5):
    V = prepend_interval(V,'babcbabd')
    if n >= 2:
        print('built ambient interval',n,len(V),flush=True)
        ts = extract(V,n)
        print('intrinsic test n',n,test(ts),flush=True)
        for w,source in ts.items():
            alltops.setdefault(w,source)
print('mixed star, deduplicated across n:',test(alltops),flush=True)
```
