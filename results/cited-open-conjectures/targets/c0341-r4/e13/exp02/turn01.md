```python
from itertools import product, combinations
from collections import Counter

n = 13
profiles = set()
for steps in product((-1, 1), repeat=13):
    d = (13 - sum(steps)) // 2
    if d % 2:
        continue
    seq = [d]
    for s in steps:
        seq.append(seq[-1] + s)
    if min(seq) >= 1 and max(seq) <= 12:
        profiles.add(tuple(x if i % 2 == 0 else 13-x for i,x in enumerate(seq)))
U = sorted({p[:7] for p in profiles})
V = sorted({p[6:] for p in profiles})
caps = [(i,j) for i,u in enumerate(U) for j,v in enumerate(V)
        if u[0]+v[-1] in (12,14) and u[-1]+v[0] in (12,14)]
print("profiles, restrictions, legal caps:", len(profiles), len(U), len(V), len(caps))

# A folded C13 -> C11 coloring gives exact integer masses at scale one.
hub = [sum(1 << x for x in t) for t in combinations(range(11),5)]
pairs = [(a,b) for a in hub for b in hub if not a & b]
full = (1 << len(pairs))-1
rim = [sum(1 << ((q+2*t)%11) for t in range(5)) for q in range(11)]
def pack(bs):
    return int.from_bytes(bytes(sum(int(x) << j for j,x in enumerate(bs[i:i+8]))
                                for i in range(0,len(bs),8)), "little")
allow = {}
for h in (0,1):
    for q,r in enumerate(rim):
        ov = [(p[h] & r).bit_count() for p in pairs]
        for e in range(2,13,2):
            allow[h,q,e] = pack([5-e//2 <= z <= 6-e//2 for z in ov])

def arc(h, q, es):
    bits = full
    for a,e in zip(q,es):
        bits &= allow[h,a,e]
    return bits

folds = [0]*len(caps)
for f in range(13):
    q = [0]
    for i in range(13):
        q.append((q[-1] + (-1 if i == f else 1)) % 11)
    assert q[-1] == 0 and all(not rim[a]&rim[b] for a,b in zip(q,q[1:]))
    us = [arc(0,q[:7],u) for u in U]
    vs = [arc(1,q[6:],v) for v in V]
    for c,(i,j) in enumerate(caps):
        if us[i] & vs[j]:
            folds[c] |= 1 << f

def missing(m):
    return [s for s in range(13) if not m & ((1<<s)|(1<<((s+1)%13)))]
print("number of extendable exceptional edges per cap:", sorted(Counter(m.bit_count() for m in folds).items()))
print("number of roots not yet certified at exact minimum 0 per cap:",
      sorted(Counter(len(missing(m)) for m in folds).items()))
print("zero minima certified / total:", sum(13-len(missing(m)) for m in folds), "/", 13*len(caps))
print("distinct exceptional-edge signatures:", len(set(folds)))
examples = sorted(range(len(caps)), key=lambda c:(-len(missing(folds[c])), folds[c].bit_count(), c))
for c in examples[:5]:
    i,j = caps[c]
    print("cap", U[i], V[j], "extendable edges", [s for s in range(13) if folds[c]>>s&1],
          "unpriced roots", missing(folds[c]))
```
