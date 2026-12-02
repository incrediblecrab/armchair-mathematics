```python
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from random import Random
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

start = monotonic()
n, K = 13, 16796
ch = [(i,j) for i in range(n) for j in range(i+2,n) if (i,j)!=(0,12)]
bit = {e:1<<k for k,e in enumerate(ch)}
ear = [bit[tuple(sorted(((i-1)%13,(i+1)%13)))] for i in range(13)]

@cache
def tri(i,j):
    if j-i <= 2:
        return ((),)
    return tuple(l+r+(((i,k),) if k-i>1 else ())+(((k,j),) if j-k>1 else ())
                 for k in range(i+1,j) for l in tri(i,k) for r in tri(k,j))

piv = {}
for U in tri(0,11):
    D = sorted([1,11]+[j for i,j in U if i==0])
    d = sum(1<<j for j in D)
    q = sum(bit[i+1,j+1] for i,j in U if i)
    for x in D:
        t = q | sum(bit[1,j+1] for j in D if 1<j<=x) | sum(bit[0,j+1] for j in D if x<=j<11)
        assert t not in piv
        piv[t] = q,d,x
assert len(piv)==58786

def meet(t,u):
    q,d,x = piv[t]
    p,e,y = piv[u]
    h = d&e
    v = h & ~2
    return bool(q&p or min(x,y)>=(v&-v).bit_length()-1
                or max(x,y)<=(h&~(1<<11)).bit_length()-1)

def rotm(m,r):
    return ((m<<r)|(m>>(13-r)))&8191

rotbit = {b:bit[tuple(sorted(((i+1)%13,(j+1)%13)))] for (i,j),b in bit.items()}
def rot(t):
    z = 0
    while t:
        b = t&-t
        z |= rotbit[b]
        t ^= b
    return z

# This is the complementary interval branch to the two-ear-anchor branches:
# no selected interval may contain a pivot whose lift has exactly two ears.
# A bin of disjoint singleton pivots bounds every possible interval assignment.
res = {}
for t in piv:
    m = sum(1<<i for i,b in enumerate(ear) if b&t)
    if m.bit_count()>=3:
        res[t] = m
shapes = sorted({min(rotm(m,r) for r in range(13)) for m in set(res.values())})
sid = {m:i for i,m in enumerate(shapes)}
orient = []
group = [[] for _ in shapes]
for t,m in sorted(res.items()):
    if m not in sid:
        continue
    orbit = [t]
    for _ in range(12):
        orbit.append(rot(orbit[-1]))
    assert len(set(orbit))==13 and rot(orbit[-1])==t
    assert all(res[u]==rotm(m,r) for r,u in enumerate(orbit))
    group[sid[m]].append(len(orient))
    orient.append(orbit)
assert 13*len(orient)==len(res)
print("remaining pivot orbits by ear count:",
      sorted(Counter({k:sum(len(g) for m,g in zip(shapes,group) if m.bit_count()==k)
                      for k in range(3,7)}).items()),flush=True)

# Templates only guide the search; an ear-disjoint template is NOT itself
# a bin. All ten actual chords of each chosen lift are checked below.
items = [(s,r,rotm(m,r)) for s,m in enumerate(shapes) for r in range(13)]
tpl = defaultdict(list)
def visit(ss,rr,mask,first):
    tpl[ss].append(rr)
    if 13-mask.bit_count()<3:
        return
    for j in range(first,len(items)):
        s,r,m = items[j]
        if not m&mask:
            visit(ss+(s,),rr+(r,),mask|m,j+1)
for s,m in enumerate(shapes):
    visit((s,),(0,),m,13*s)
keys = sorted(tpl)
I,J = [],[]
for j,key in enumerate(keys):
    for i in key:
        I.append(i); J.append(j)
A = csc_matrix((np.ones(len(I)),(I,J)),shape=(len(shapes),len(keys)))
counts = np.array(list(map(len,group)))
lp0 = linprog(np.ones(len(keys)),A_eq=A,b_eq=counts,bounds=(0,None),method="highs")
assert lp0.success
print("unrounded template guidance (not a chord certificate):",lp0.fun,
      "bin-orbit budget",K//13,"templates",len(keys),flush=True)

def choose(key, buckets, rng):
    for attempt in range(90):
        rr = rng.choice(tpl[key])
        used, chosen, indexes = 0, [], []
        for s,r in zip(key,rr):
            if not buckets[s]:
                break
            j = rng.randrange(len(buckets[s]))
            o = buckets[s][j]
            t = orient[o][r]
            if t&used or (s,j) in indexes:
                break
            used |= t
            chosen.append((o,r))
            indexes.append((s,j))
        else:
            for s,j in sorted(indexes,reverse=True):
                buckets[s].pop(j)
            return chosen
    return None

def verify(bins):
    seen = set()
    h = sha256()
    for pack in bins:
        h.update(bytes([len(pack)]))
        for r in range(13):
            ts = [orient[o][(i+r)%13] for o,i in pack]
            assert all(not(t&u) and not meet(t,u)
                       for k,t in enumerate(ts) for u in ts[:k])
            assert not seen.intersection(ts)
            seen.update(ts)
            for t in ts:
                h.update(t.to_bytes(9,'little'))
    assert seen==set(res)
    return h.hexdigest()

best = 5000
for seed in range(24):
    if monotonic()-start>235:
        break
    rng = Random(86001+seed)
    buckets = [g.copy() for g in group]
    packs, blocked = [],set()
    phases = []
    for phase in range(75):
        c = list(map(len,buckets))
        if not sum(c) or len(packs)+sum(c)<=1292:
            break
        ids = [j for j,k in enumerate(keys) if j not in blocked and
               all(c[s]>=k.count(s) for s in set(k))]
        obj = [1+0.0005*rng.random() for j in ids]
        lp = linprog(obj,A_eq=A[:,ids],b_eq=c,bounds=(0,None),method="highs")
        assert lp.success
        active = [(ids[i],int(z+1e-7)) for i,z in enumerate(lp.x) if z>=1-1e-7]
        if not active:
            i = max(range(len(ids)), key=lambda i:lp.x[i])
            active = [(ids[i],1)]
        rng.shuffle(active)
        active.sort(key=lambda jz:-len(keys[jz[0]]))
        before = len(packs)
        for j,amount in active:
            k = keys[j]
            for _ in range(amount):
                b = choose(k,buckets,rng)
                if b is None:
                    blocked.add(j)
                    break
                packs.append(b)
        phases.append((len(packs)-before,sum(map(len,buckets))))
        if monotonic()-start>245:
            break
    packs.extend([(o,0)] for g in buckets for o in g)
    if len(packs)<best:
        best=len(packs)
        digest=verify(packs)
        print("verified seed",86001+seed,"bin orbits",best,"actual bins",13*best,
              "sizes",sorted(Counter(map(len,packs)).items()),"digest",digest,
              "first/last phases",phases[:2],phases[-3:],"seconds",round(monotonic()-start,1),
              flush=True)
    if best<=1292:
        break
print("residual branch certified:",13*best<=K,"best exact bin count:",13*best)
```
