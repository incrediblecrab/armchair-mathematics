```python
from collections import Counter
from itertools import product
import numpy as np

# One of three indexed arms. Vertex 7 is the common black hub, excluded
# from arm weight. Each of these 11 edges independently gets raw, L, or R.
E = [(a,b) for a in range(3) for b in range(3,6) if (a,b)!=(0,3)]
E += [(0,6),(3,6),(6,7)]
end = [(1<<a)|(1<<b) for a,b in E]
N = 1<<len(E)
all_edges = N-1
hub = 1<<7
incident = [0]*N
for m in range(1,N):
    b = m & -m
    incident[m] = incident[m^b] | end[b.bit_length()-1]
pc = np.array([m.bit_count() for m in range(N)], dtype=np.int16)
pow2 = np.array([1<<j for j in range(31)], dtype=np.uint32)

actions = []
for flip,p,q in product(range(2),repeat=3):
    v = [0,2,1,3,4,5,6,7] if p else list(range(8))
    if q:
        v[4],v[5] = v[5],v[4]
    if flip:
        v[:6] = [(a+3)%6 for a in v[:6]]
    actions.append([1<<E.index(tuple(sorted((v[a],v[b])))) for a,b in E])
assert len(set(map(tuple,actions))) == 8

colors = []
for c in range(128):
    black = c|hub
    bb = sum(1<<j for j,e in enumerate(end) if e&black==e)
    ww = sum(1<<j for j,e in enumerate(end) if not e&black)
    colors.append((c.bit_count()+11,black,bb,ww,all_edges^(bb|ww)))

def profiles(T):
    sub = [0]
    while sub[-1]!=T:
        sub.append((sub[-1]-T)&T)
    rs = np.array(sub,dtype=np.int32)
    # Index i denotes arm weight 2i-29: 7 original vertices and
    # at most 11 midpoint/cap contributions, each of magnitude at most 2.
    free = np.zeros(len(rs),dtype=np.uint32)
    used = np.zeros_like(free)
    for k,black,bb,ww,cross in colors:
        raw = (bb|ww)&~T
        u = incident[raw]
        if u.bit_count()!=2*raw.bit_count():
            continue
        x = T&cross
        if x.bit_count()>8-u.bit_count():
            continue
        jobs = []
        w = x
        while w:
            b = w & -w
            w ^= b
            pair = end[b.bit_length()-1]
            jobs.append((b,pair&black,pair&~black))
        jobs.sort(key=lambda j: not bool((j[1]|j[2])&u))
        def choices(i,occupied,pos):
            if i==len(jobs):
                yield bool(occupied&hub),pos
                return
            b,a,d = jobs[i]
            if not occupied&a:
                yield from choices(i+1,occupied|a,pos|b)
            if not occupied&d:
                yield from choices(i+1,occupied|d,pos)
        down,up = pc[rs&bb],pc[rs&ww]
        for takes_hub,pos in choices(0,u,0):
            base = k+pc[rs&pos]-pc[rs&(x^pos)]
            lo,hi = base-down,base+up
            # Every integer index in this interval is attained: independent
            # monochromatic R edges each optionally change the index by one.
            support = pow2[hi+1]-pow2[lo]
            if takes_hub:
                used |= support
            else:
                free |= support
    return sub,free.tolist(),(used|free).tolist()

counts = Counter()
example = {}
seen = set()
reps = 0
for T in range(N):
    if T in seen:
        continue
    idx = [j for j in range(11) if T>>j&1]
    orb = {sum(a[j] for j in idx) for a in actions}
    assert not (seen&orb)
    seen.update(orb)
    reps += 1
    sub,free,permitted = profiles(T)
    if T==0:
        assert (free,permitted)==([1<<14],[1<<14])
    for r,f,p in zip(sub,free,permitted):
        counts[f,p] += len(orb)
        example.setdefault((f,p),(T,r))
assert len(seen)==N and sum(counts.values())==3**11
print("Arm edge order:", E)
print("Subdivision-mask orbits, labeled arms, distinct (free,permitted) supports:",
      reps,sum(counts.values()),len(counts),flush=True)

def has(s,w):
    return bool(s & (1<<((w+29)//2)))

by_guarantee = Counter()
for (f,p),n in counts.items():
    by_guarantee[has(f,-1),has(f,1) and has(p,-1)] += n
print("Arm counts by (free -1, [free +1 and permitted -1]):",
      sorted(by_guarantee.items()),flush=True)

def sumset(a,b):
    if a.bit_count()>b.bit_count():
        a,b = b,a
    out = 0
    while a:
        t = a&-a
        a ^= t
        out |= b<<(t.bit_length()-1)
    return out

arms = sorted(counts)
pairs = Counter()
pair_ex = {}
for i,A in enumerate(arms):
    f,p = A
    for j in range(i+1):
        B = arms[j]
        g,q = B
        key = sumset(f,g),sumset(p,g)|sumset(f,q)
        pairs[key] += counts[A]*counts[B]*(1 if i==j else 2)
        pair_ex.setdefault(key,(example[A],example[B]))
assert sum(pairs.values())==3**22
print("Distinct two-arm profiles:",len(pairs),flush=True)

def reflect(s,k):
    return sum(1<<(k-j) for j in range(30) if s>>j&1)

hist = [0]*8
samples = {}
for A in arms:
    f,p = A
    # After adding the black hub, D = 2*(sum of three indices)-86.
    # Bit j of the output mask records fixed-black-hub D = -2, 0, +2.
    req = [(reflect(f,k),reflect(p,k)) for k in (42,43,44)]
    for B,n in pairs.items():
        g,q = B
        mask = sum(1<<j for j,(rf,rp) in enumerate(req) if (q&rf) or (g&rp))
        hist[mask] += counts[A]*n
        samples.setdefault(mask,pair_ex[B]+(example[A],))
assert sum(hist)==3**33
print("Three-arm labeled counts by fixed-black-hub target mask 0..7:",hist)
print("Counts [neither, zero only, magnitude two only, both]:",
      [hist[0],hist[2],hist[1]+hist[4]+hist[5],hist[3]+hist[6]+hist[7]])
print("One triple of (subdivision mask, R submask) for each attained mask:",samples)
```
