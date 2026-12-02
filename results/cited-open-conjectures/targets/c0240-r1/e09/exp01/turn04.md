```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd
import numpy as np

# Four occupied step-cosets, at least one full. The quotient max-gap
# vertex from turn 3 gives k <= 3^3=27, preserving all source triple
# equalities. We allow arbitrary subsets in the other three cosets;
# this includes every allowed run placement, even with multiple full cycles.
S = np.arange(512, dtype=np.int32)
pc = np.array([s.bit_count() for s in range(512)])
subcnt = 1 << pc
below = (S[:,None] & S[None,:]) == S[None,:]

def small_pool(w, period=1):
    live = w >= 3*period
    live[0] = True
    while True:
        L = int(live.sum())
        new = live & (w*(L-subcnt)+subcnt > 512)
        new[0] = True
        if not np.any(new & (pc >= 3)):
            return True
        if np.array_equal(new, live):
            return False
        live = new

# Upper bound on the number of phase shifts embedding any p-set into
# any a-set of Z/h; no assumptions about partial-run shapes.
@lru_cache(None)
def phase_caps(h):
    full = (1<<h)-1
    caps = np.zeros((h+1,h+1),dtype=np.int32)
    for X in range(1<<h):
        rot = [((X<<i)&full)|(X>>(h-i)) for i in range(h)]
        for Y in range(1<<h):
            a,p = Y.bit_count(),X.bit_count()
            caps[a,p] = max(caps[a,p],sum((z&~Y)==0 for z in rot))
    return caps

@lru_cache(None)
def traces(sizes):
    out = []
    j = 0
    for a in sizes:
        out.append(pc[(S>>j) & ((1<<a)-1)])
        j += a
    return out

def coarse(k,C,sizes):
    h = sizes[0]
    caps = phase_caps(h)
    occ = dict(zip(C,sizes))
    w = np.zeros(512,dtype=np.int32)
    for d in {(x-y)%k for x in C for y in C}:
        z = np.full(512,h,dtype=np.int32)
        for x,p in zip(C,traces(sizes)):
            z = np.minimum(z,caps[occ.get((x+d)%k,0),p])
        w += z
    return small_pool(w)

def exact(n,D):
    # For nonempty I subset D let w(I) count shifts carrying I into D.
    # Inside a fixed host, each live J contributes 1/w(I union J).
    # Summing over all host shifts containing I counts each compatible
    # J exactly once, including when a host or an omission is periodic.
    pre, image = {}, {}
    for i,x in enumerate(D):
        for j,y in enumerate(D):
            d = (y-x)%n
            pre[d] = pre.get(d,0) | 1<<i
            image.setdefault(d,[]).append((i,j))
    w = below[list(pre.values())].sum(axis=0).astype(np.int32)
    period = sum(a==511 for a in pre.values())
    if small_pool(w,period):
        return 0
    live = w >= 3*period
    live[0] = True
    src,dst = [],[]
    for d,L in image.items():
        a,b = [0],[0]
        for i,j in L:
            a += [s | (1<<i) for s in a]
            b += [s | (1<<j) for s in b]
        src.extend(a[1:])
        dst.extend(b[1:])
    src,dst = np.array(src),np.array(dst)
    # Superset Mobius inversion of 2520/w; w(empty) is immaterial.
    coef = np.zeros(512,dtype=np.int64)
    assert np.all(2520 % w[1:] == 0)
    coef[1:] = 2520//w[1:]
    for bit in range(9):
        v = coef.reshape(-1,2,1<<bit)
        v[:,0] -= v[:,1]
    while True:
        cnt = live.astype(np.int64)
        for bit in range(9):
            v = cnt.reshape(-1,2,1<<bit)
            v[:,1] += v[:,0]
        f = cnt*coef
        for bit in range(9):
            v = f.reshape(-1,2,1<<bit)
            v[:,0] += v[:,1]
        deg = np.zeros(512,dtype=np.int64)
        np.add.at(deg,src,f[dst])
        assert np.all(deg[1:]%2520==0)
        new = live & (deg > 512*2520)
        new[0] = True
        if not np.any(new & (pc>=3)):
            return 0
        if np.array_equal(new,live):
            return int(new.sum())
        live = new

def winding(C,k):
    seen = {}
    out = []
    for i,j in combinations_with_replacement(range(len(C)),2):
        v = C[i]+C[j]
        b,z = seen.setdefault(v%k,(len(seen),v))
        out.append((b,(v-z)//k))
    return tuple(out)

def phase_models(k,C,sizes):
    h = sizes[0]
    opts = [list(combinations(range(h),s)) for s in sizes[1:]]
    # Translating all phases simultaneously fixes the first, full fiber.
    # Choose the least rotation of the first non-full phase pattern.
    for i,s in enumerate(sizes[1:]):
        if s<h:
            opts[i] = [p for p in opts[i] if
                       p == min(tuple(sorted((a+b)%h for a in p)) for b in range(h))]
            break
    for Z in product(*opts):
        yield tuple(c+j*k for c,p in zip(C,(range(h),)+Z) for j in p)

for h in range(3,7):
    size_options = [(h,)+t for t in combinations_with_replacement(range(1,h+1),3)
                    if sum(t)==9-h]
    stats, counts, positive = Counter(), Counter(), []
    cache = {}
    for k in range(4,28):
        n = h*k
        units = [u for u in range(1,k) if gcd(u,k)==1]
        for sizes in size_options:
            seen = set()
            for T in combinations(range(1,k),3):
                if gcd(k,*T)!=1:
                    continue
                for c in permutations(T):
                    if any(sizes[i+1]==sizes[j+1] and c[i]>c[j]
                           for i,j in combinations(range(3),2)):
                        continue
                    if c in seen:
                        continue
                    for u in units:
                        t = [u*x%k for x in c]
                        for s in set(sizes[1:]):
                            ix = [i for i in range(3) if sizes[i+1]==s]
                            vals = sorted(t[i] for i in ix)
                            for i,v in zip(ix,vals):
                                t[i]=v
                        seen.add(tuple(t))
                    C = (0,)+c
                    if n<=24:
                        stats["small quotient/size orbits"] += 1
                        continue
                    key = sizes,winding(C,k)
                    if key not in cache:
                        if coarse(k,C,sizes):
                            cache[key] = ("coarse",0)
                        else:
                            tally = Counter(exact(n,D) for D in phase_models(k,C,sizes))
                            counts.update(tally)
                            bad = sum(v for r,v in tally.items() if r)
                            cache[key] = ("exact",bad)
                            if bad:
                                positive.append((n,C,sizes,sorted(tally.items())))
                    method,bad = cache[key]
                    stats[method+" orbits"] += 1
                    if bad:
                        stats["positive quotient/size orbits"] += 1
    print("h",h,"quotient/size orbits",dict(stats),"winding keys",len(cache),
          "phase representatives by core",sorted(counts.items()),
          "positive keys",len(positive),"examples",positive[:12],flush=True)
```
