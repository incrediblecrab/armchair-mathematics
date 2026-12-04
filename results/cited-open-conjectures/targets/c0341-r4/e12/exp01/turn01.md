```python
from itertools import product, combinations_with_replacement
from collections import Counter
import time
import numpy as np

start = time.monotonic()
n = 13
arcs = [tuple(range(7)), tuple(range(6, 13)) + (0,)]
profiles = set()
for steps in product((-1, 1), repeat=13):
    d0 = (13 - sum(steps)) // 2
    if d0 % 2:
        continue
    d = [d0]
    for step in steps:
        d.append(d[-1] + step)
    if min(d) >= 1 and max(d) <= 12:
        assert d[-1] == 13 - d0
        profiles.add(tuple(d[i] if i % 2 == 0 else 13-d[i] for i in range(13)))
assert len(profiles) == 4083
A, B = [np.array(sorted({tuple(p[i] for i in arc) for p in profiles}),
                 dtype=np.int16) for arc in arcs]

# In the parity double cover, each restricted hub excursion can be
# replaced by a no-longer rim walk of the same parity: antipodality
# and Lipschitzness give d_i+d_j >= dist_26(i,j).
def lifts(arc, P):
    e = np.array([i if i % 2 == 0 else i+13 for i in arc])
    return np.r_[e, (e+13) % 26], np.c_[P, 13-P]
ea, da = lifts(arcs[0], A)
eb, db = lifts(arcs[1], B)
D = abs(ea[:, None] - eb)
D = np.minimum(D, 26-D)
dist = (da[:, :, None] + D).min(axis=1)
even_uv = np.full((len(A), len(B)), 100, dtype=np.int16)
for j in range(len(eb)):
    np.minimum(even_uv, dist[:, j, None]+db[:, j], out=even_uv)
# Cycles containing uv are short and odd iff its deletion leaves
# an even u-v path of length <12. A shortest such path needs only
# one spoke of each hub, by the rim replacement property.
ai, bi = np.where(even_uv >= 12)
shared = A[:, (0,-1)][:, None, :] + B[:, (-1,0)][None, :, :]
assert np.array_equal(even_uv >= 12, ((12 <= shared) & (shared <= 14)).all(axis=2))
print("full/restricted profiles:", len(profiles), len(A), len(B))
print("raw caps:", len(A)*len(B), "legal:", len(ai),
      "even u-v distances:", sorted(Counter(even_uv.ravel().tolist()).items()), flush=True)

# Four integer arrays indexed by q, cap ID. The vertex is i=2q mod 13.
# A missing spoke imposes just 0 <= overlap <= 30.
def bounds(arc, P, ix):
    lo = np.zeros((13,len(ix)), np.int16)
    hi = np.full_like(lo,30)
    for j,i in enumerate(arc):
        q = (7*i) % 13
        lo[q] = np.maximum(0,30-3*P[ix,j])
        hi[q] = np.minimum(30,36-3*P[ix,j])
    return lo,hi
ul,uh = bounds(arcs[0], A, ai)
vl,vh = bounds(arcs[1], B, bi)
q = np.arange(13)
r,s = (q+1)%13, (q-5)%13
wrap = (r < s)[:,None]
last = (q==12)[:,None]
sample = None

def test(ids, holes, su, sv):
    global sample
    h = np.array(holes, dtype=np.int16)[:,None]
    cap = 5-h
    period = 30-su
    assert min(holes)>=0 and max(holes)<=5 and sum(holes)==5+su+sv and su+sv<=1
    joint = sum(np.roll(cap,j,axis=0) for j in range(6))
    lo = np.maximum(ul[:,ids], joint-vh[:,ids])
    hi = np.minimum(uh[:,ids], joint-vl[:,ids])
    # x_j=P_{j+1}-P_j, P_{j+13}=P_j+period.  The v hub gets cap_j-x_j.
    # All four edge types are ordinary integer difference constraints.
    c1 = np.roll(cap-period*last,1,axis=0)
    c2 = period*last
    c3 = np.roll(hi-period*wrap,1,axis=0)
    c4 = np.roll(period*wrap-lo,-5,axis=0)
    p = np.zeros(lo.shape,dtype=np.int16)
    for _ in range(13):
        t = np.minimum(p,np.roll(p,1,axis=0)+c1)
        np.minimum(t,np.roll(p,-1,axis=0)+c2,out=t)
        np.minimum(t,np.roll(p,6,axis=0)+c3,out=t)
        np.minimum(t,np.roll(p,-6,axis=0)+c4,out=t)
        if np.array_equal(t,p):
            break
        if _ < 12:
            p = t
    ok = np.all(t == p,axis=0)
    if ok.any():
        w = p[:,ok]
        x = np.roll(w,-1,axis=0)-w+period*last
        y = cap-x
        good = ids[ok]
        assert (x>=0).all() and (y>=0).all() and (x+y<=5).all()
        assert (x.sum(axis=0)+su==30).all() and (y.sum(axis=0)+sv==30).all()
        for v,L,H in [(x,ul,uh),(y,vl,vh)]:
            z = sum(np.roll(v,j,axis=0) for j in range(6))
            assert (z>=L[:,good]).all() and (z<=H[:,good]).all()
        if sample is None:
            g = good[0]
            sample = (A[ai[g]].tolist(), B[bi[g]].tolist(),
                      x[:,0].tolist(), y[:,0].tolist(), su, sv)
    return ids[~ok]

def patterns():
    seen = set()
    for su,sv in [(0,0),(1,0),(0,1)]:
        m = 5+su+sv
        seeds = [[13*j//m for j in range(m)], list(range(m)),
                 [(2*j)%13 for j in range(m)], [0]*(m-1)+[1]]
        if m==5:
            seeds.append([0]*5)
        for seed in seeds:
            for rot in range(13):
                h = tuple(seed.count((j-rot)%13) for j in range(13))
                key = (h,su,sv)
                if key not in seen:
                    seen.add(key)
                    yield key
    for su,sv in [(0,0),(1,0),(0,1)]:
        for entries in combinations_with_replacement(range(13),5+su+sv):
            h = tuple(entries.count(j) for j in range(13))
            key = (h,su,sv)
            if max(h)<=5 and key not in seen:
                yield key

left = np.arange(len(ai))
levels = []
for k,(h,su,sv) in enumerate(patterns(),1):
    before = len(left)
    left = np.concatenate([test(left[i:i+4096],h,su,sv)
                           for i in range(0,before,4096)])
    if len(left)!=before:
        levels.append((k,before-len(left)))
    if not len(left) or time.monotonic()-start > 180:
        break
print("omission patterns tested:",k,"exact colorings certified:",len(ai)-len(left),
      "unresolved:",len(left),"seconds:",round(time.monotonic()-start,1))
print("first successful pattern counts:",levels[:25],"last:",levels[-5:])
print("sample (even spoke lengths in arc order, two mask-count vectors, spare usage):",sample)
if len(left):
    print("first unresolved restricted-profile pairs:",
          [(A[ai[g]].tolist(),B[bi[g]].tolist()) for g in left[:5]])
else:
    print("certified ordered cap-pair/twist choices:",26*len(ai)**2)
```
