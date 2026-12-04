```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from math import isqrt
import numpy as np

def mask(s):
    return sum(1 << i for i in s)

def ix(m):
    return tuple(i for i in range(57) if (m >> i) & 1)

def placements(s):
    return {mask(a+d*j for j in t)
            for t in (s, tuple(s[-1]-j for j in s))
            for d in range(1,56//s[-1]+1)
            for a in range(57-d*s[-1])}

def canonical(m):
    s = ix(m)
    return min(tuple(i-s[0] for i in s), tuple(s[-1]-i for i in reversed(s)))

def digest(s):
    return sha256(b"".join(int(m).to_bytes(8,"little") for m in sorted(s))).hexdigest()

B = tuple(i for i in range(57) if isqrt(1+24*i)**2==1+24*i)
bm = mask(B)
S = (0,1,12,22,51,53)
cs = {}
for p in (19,23,29,31):
    r = {x*x%p for x in range(1,p)}
    cs[p] = {mask(i for i in range(57) if (i+t)%p in k)
             for k in (r|{0},set(range(p))-r) for t in range(p)}

raw = set()
for s in placements(S):
    for c in {a&b for a in cs[19] if a&s==s for b in cs[23] if b&s==s}:
        raw.update(s|mask(t) for t in combinations(ix(c^s),7))
a = np.array(sorted(raw),dtype=np.uint64)
def has(ms):
    out = np.zeros(len(a),dtype=bool)
    for m in ms:
        out |= (a & np.uint64(m))==np.uint64(m)
    return out

old = [(0,1,2,31,53,55),(0,1,11,12,23,24),(0,2,24,26,53,55),
       (0,3,22,25,51,54),(0,1,3,13,53,54),(0,1,23,41,52,54),
       (0,1,2,12,53,55),(0,1,11,30,41,52)]
a = a[~has(set.union(*(placements(s) for s in old+[(0,1,2,3)])))]
lut = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
for d in range(1,12):
    for n in range(6,min(51,56//d+1)+1):
        cap = sum(i<n for i in B)
        w0 = mask(j*d for j in range(n))
        for t in range(57-(n-1)*d):
            if n<51 and n not in B and (t>=d or t+n*d<57):
                continue
            b = (a & np.uint64(w0<<t)).view(np.uint8).reshape(-1,8)
            a = a[lut[b].sum(axis=1)<=cap]

rows = [
((2,13,18,31,53),(19,23)), ((2,13,18,41,53),(19,29,31)),
((2,13,27,41,53),(19,29,31)), ((2,13,31,41,53),(19,23)),
((2,13,18,48,53),(19,29,31)), ((1,12,22,51,53),(19,23)),
((1,22,35,40,53),(19,23,29)), ((2,13,18,31,52),(19,23)),
((2,13,31,46,53),(19,)), ((2,27,38,41,53),(23,29)),
((1,12,15,51,53),(23,29)), ((1,12,17,30,51),(19,23,31)),
((2,18,27,31,51),(19,)), ((5,22,35,40,53),(19,23,29)),
((2,27,31,48,53),(19,)), ((1,12,37,40,52),(19,23,29,31))]
bad = {}
for p in cs:
    ok = np.zeros(len(a),dtype=bool)
    for c in cs[p]:
        ok |= (a & np.uint64((1<<57)-1-c))==0
    bad[p] = ~ok
cut = np.zeros(len(a),dtype=bool)
for s,ps in rows:
    cut |= has(placements((0,)+s)) & np.logical_or.reduce([bad[p] for p in ps])
fresh = list(map(int,a[~cut]))
assert digest(fresh)=="50a46f774413f7b249419c4fdf4a8ae81defc17812327cfe1581c4201329f51f"

# Distinguish genuinely full-span shapes from translations/padding of
# a shorter 13-hit pattern; then quantify overlaps with named prior filters.
def summarize(title, ms):
    shapes = {canonical(m) for m in ms}
    print(title, "masks",len(ms),"<10",sum((m&bm).bit_count()<10 for m in ms),
          "canonical shapes by minimal length", sorted(Counter(s[-1]+1 for s in shapes).items()),
          "mask digest",digest(ms))
    if shapes:
        print("first shape",min(shapes))

summarize("baseline new",fresh)
span55 = [m for m in fresh if canonical(m)[-1]+1>=55]
summarize("after reported Q(54)=12",span55)

# Explicit conditional filter: a 12-hit intersection in any length-52
# window must be B or its reflection. Check even windows clipped by [0,56].
W = (1<<52)-1
ties = {bm,mask(51-i for i in B)}
def rigid52(m):
    for t in range(-51,57):
        h = ((m>>t) if t>=0 else (m<<(-t))) & W
        if h.bit_count()>=12 and h not in ties:
            return False
    return True
rigid = [m for m in span55 if rigid52(m)]
summarize("also imposing reported benchmark-only length-52 rigidity",rigid)
prior5 = placements((0,3,4,10,13))
last = [m for m in rigid if not any((m&v)==v for v in prior5)]
summarize("also removing the named historical quintuple",last)
```
