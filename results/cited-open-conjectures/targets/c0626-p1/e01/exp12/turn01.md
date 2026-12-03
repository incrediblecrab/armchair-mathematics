```python
from itertools import product
from functools import reduce
from operator import xor
from collections import Counter

n = 4
zero = [tuple(j for j in range(7) if m >> j & 1)
        for m in range(128)
        if reduce(xor, (j+1 for j in range(7) if m >> j & 1), 0) == 0]
print("full and punctured binary-zero size distributions:",
      sorted(Counter(map(len, zero)).items()),
      sorted(Counter(len(s) for s in zero if 6 not in s).items()))

def terms(tags, punct=False):
    return Counter((len(s), sum(tags[j] for j in s) % n)
                   for s in zero if not punct or 6 not in s)

def mask(p):
    return sum(1 << (4*d+r) for d,r in p)

def minimal(items):
    kept = []
    for a in sorted(set(items), key=lambda x:(x.bit_count(),x)):
        if not any((a & b) == b for b in kept):
            kept.append(a)
    return kept

F, H = {}, {}
for tags in product(range(4), repeat=7):
    F.setdefault(mask(terms(tags)), tags)
    H.setdefault(mask(terms(tags, True)), tags)
f, h = minimal(F), minimal(H)
print("distinct full / punctured supports:",len(F),len(H))
print("inclusion-minimal supports:",len(f),len(h))
def decode(a):
    return [(i//4,i%4) for i in range(32) if a>>i & 1]
print("minimal full supports:",[decode(a) for a in f])
print("minimal punctured supports:",[decode(a) for a in h])

def exact(tags, mult):
    dp = {(0,0):1}
    for t,(a,c) in enumerate(zip(tags,mult)):
        for j in range(c):
            new = Counter()
            for (s,r),v in terms(a, t==2 and j==0).items():
                for (u,z),w in dp.items():
                    if u+s <= 36:
                        new[u+s,(r+z)%4] += v*w
            dp = new
    return tuple(dp.get((36,r),0) for r in range(4))

tags = ((0,)*7,(1,)*7,(0,1,2,3,0,1,2))
print("indexed length-36 counts for templates",tags,"multiplicities (3,3,4):",
      exact(tags,(3,3,4)))
```
