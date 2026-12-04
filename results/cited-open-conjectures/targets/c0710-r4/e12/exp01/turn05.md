```python
from itertools import combinations
from math import isqrt
from hashlib import sha256
from collections import Counter
import numpy as np

def mask(indices):
    return sum(1 << i for i in indices)

def indices(m):
    return tuple(i for i in range(57) if (m >> i) & 1)

def placements(s):
    return sorted({mask(a+d*i for i in t)
                   for t in (s, tuple(s[-1]-j for j in s))
                   for d in range(1,56//s[-1]+1)
                   for a in range(57-d*s[-1])})

def digest(a):
    return sha256(np.sort(a).astype("<u8").tobytes()).hexdigest()

B = tuple(i for i in range(57) if isqrt(1+24*i)**2 == 1+24*i)
S = (0,1,12,22,51,53)
sp = placements(S)
FULL = (1<<57)-1
containers = {}
for p in (19,23,29,31):
    squares = {i*i % p for i in range(1,p)}
    containers[p] = sorted({mask(i for i in range(57) if (t+i)%p in c)
                            for c in (squares|{0}, set(range(p))-squares)
                            for t in range(p)})

# A genuinely new mask containing an S placement necessarily passed the
# previous full-mask character tests at BOTH 19 and 23 for that placement.
# Enumerate their intersections, not the much larger unrestricted 13-set pool.
raw = set()
for s in sp:
    pairs = {a & b for a in containers[19] if a&s == s
                   for b in containers[23] if b&s == s}
    sizes = Counter()
    for c in pairs:
        free = indices(c ^ s)
        sizes[len(free)+6] += 1
        raw.update(s | mask(extra) for extra in combinations(free,7))
    print("S placement, intersection sizes:",indices(s),sorted(sizes.items()))
a = np.array(sorted(raw),dtype=np.uint64)
del raw
print("distinct candidates before combinatorial bounds:",len(a),flush=True)

def contains_any(a,ms):
    z = np.zeros(len(a),dtype=bool)
    for m in ms:
        z |= (a & np.uint64(m)) == np.uint64(m)
    return z

lut = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
def pc(x):
    return lut[x.view(np.uint8).reshape(-1,8)].sum(axis=1,dtype=np.uint8)

a = a[~contains_any(a,placements((0,1,2,3)))]
print("after 4-AP:",len(a))
for d in range(1,12):
    for n in range(6,min(51,56//d+1)+1):
        cap = sum(i<n for i in B)
        for t in range(57-(n-1)*d):
            if n<51 and n not in B and (t>=d or t+n*d<57):
                continue
            w = np.uint64(mask(t+j*d for j in range(n)))
            a = a[pc(a & w)<=cap]
print("after bounds through 51:",len(a))
old = [(0,1,2,31,53,55),(0,1,11,12,23,24),(0,2,24,26,53,55),
       (0,3,22,25,51,54),(0,1,3,13,53,54),(0,1,23,41,52,54),
       (0,1,2,12,53,55),(0,1,11,30,41,52)]
a = a[~contains_any(a,{m for s in old for m in placements(s)})]
print("after 124 old placements:",len(a))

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
for p, cs in containers.items():
    ok = np.zeros(len(a),dtype=bool)
    for c in cs:
        ok |= (a & np.uint64(FULL ^ c)) == 0
    bad[p] = ~ok
assert not bad[19].any() and not bad[23].any()
prior = np.zeros(len(a),dtype=bool)
for s,ps in rows:
    prior |= contains_any(a,placements((0,)+s)) & np.logical_or.reduce([bad[p] for p in ps])
fresh = a[~prior]
k = pc(fresh & np.uint64(mask(B)))
print("all benchmark-hit strata (k,count):",sorted(Counter(map(int,k)).items()))
print("additional masks overall:",len(fresh),digest(fresh))
print("additional masks with <10 benchmark hits:",int((k<10).sum()),digest(fresh[k<10]))
assert len(fresh[k>=10])==9 and digest(fresh[k>=10])=="828f1f5d4923b3e20ee774db8a2c3c7fc1c70e272db498667df6ab43f3bd0898"
example = indices(int(fresh[k<10].min()))
print("example with <10 benchmark hits:",example,
      "benchmark overlap:",sorted(set(example)&set(B)))

def canonical(m):
    ix = indices(m)
    return min(tuple(i-ix[0] for i in ix),tuple(ix[-1]-i for i in reversed(ix)))
shapes = {canonical(int(m)) for m in fresh}
print("up to translation/reflection, counts by minimal length:",
      sorted(Counter(s[-1]+1 for s in shapes).items()))
```
