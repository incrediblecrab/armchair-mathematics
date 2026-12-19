```python
from pathlib import Path
from itertools import combinations
from functools import reduce
from operator import or_
from hashlib import sha256
from collections import Counter
import json
import numpy as np

out, = Path(".").glob("pair_projection_*/ap.json")
out = out.parent
def mask(I):
    return sum(1 << i for i in set(I))
def indices(m):
    return [i for i in range(57) if int(m) >> i & 1]
def digest(x):
    return sha256(np.sort(x).astype("<u8").tobytes()).hexdigest()
def contained(x, m):
    m = np.uint64(m)
    return (x & m) == m
def counts(x):
    if hasattr(np, "bitwise_count"):
        return np.bitwise_count(x)
    x = x - ((x >> 1) & np.uint64(0x5555555555555555))
    x = (x & np.uint64(0x3333333333333333)) + ((x >> 2) & np.uint64(0x3333333333333333))
    return (((x + (x >> 4)) & np.uint64(0x0f0f0f0f0f0f0f0f)) * np.uint64(0x0101010101010101)) >> 56
def placements(S):
    D = max(S)
    return {mask(t+k*i for i in R) for k in range(1,56//D+1)
            for R in (S,[D-i for i in S]) for t in range(57-k*D)}

bench = [0,1,2,5,7,12,15,22,26,35,40,51]
other = sorted(set(range(57))-set(bench))
parts = []
for k in (10,11,12):
    a = np.array([mask(S) for S in combinations(bench,k)],dtype="uint64")
    b = np.array([mask(S) for S in combinations(other,13-k)],dtype="uint64")
    parts.append((a[:,None] | b).ravel())
x = np.concatenate(parts)
assert len(x) == 948465
for d in range(1,19):
    x = x[(x & (x>>d) & (x>>(2*d)) & (x>>(3*d)))==0]
print("after original-index four-AP:",len(x))

# A clipped arithmetic window inherits the bound for the full window
# by extending the underlying integer progression outside [0,56].
extra = set()
for n,L in enumerate((7,12,15,22,26,35,40,51),start=5):
    for d in range(1,56//(n-1)+1):
        for t in range(57-(n-1)*d):
            w = mask(range(t,min(t+L*d,57),d))
            if t+(L-1)*d<=56:
                x = x[counts(x & np.uint64(w)) < n]
            elif t<d:
                extra.add((n,w))
print("after complete short windows:",len(x))
before_clip = x
for n,w in sorted(extra):
    x = x[counts(x & np.uint64(w)) < n]
print("after clipped short windows:",len(x))
old = [[0,*s] for s in [(1,2,31,53,55),(1,11,12,23,24),(2,24,26,53,55),
    (3,22,25,51,54),(1,3,13,53,54),(1,23,41,52,54),(1,2,12,53,55),(1,11,30,41,52)]]
oldp = set.union(*(placements(S) for S in old))
assert len(oldp)==124
pool_hash = "455d66388d200bcc81f549f16c75c5e2bb8bcd3ec69e9db5a54ed915176f6c7a"
for tag,P in (("complete",before_clip),("clipped",x)):
    for w in oldp:
        P = P[~contained(P,w)]
    print(tag,"after old placements:",len(P),digest(P))
    if digest(P)==pool_hash:
        break

rows = [
((2,13,18,31,53),(19,23)), ((2,13,18,41,53),(19,29,31)),
((2,13,27,41,53),(19,29,31)), ((2,13,31,41,53),(19,23)),
((2,13,18,48,53),(19,29,31)), ((1,12,22,51,53),(19,23)),
((1,22,35,40,53),(19,23,29)), ((2,13,18,31,52),(19,23)),
((2,13,31,46,53),(19,)), ((2,27,38,41,53),(23,29,31)),
((1,12,15,51,53),(23,31)), ((1,12,17,30,51),(19,23,31)),
((2,18,27,31,51),(19,)), ((5,22,35,40,53),(19,23,29)),
((2,27,31,48,53),(19,)), ((1,12,37,40,52),(19,23,29,31))]
bad = {}
for p in (19,23,29,31):
    qr = {j*j%p for j in range(1,p)}
    fits = np.zeros(len(P),dtype=bool)
    for t in range(p):
        for positive in (False,True):
            reject = mask(i for i in range(57) if (i+t)%p and (((i+t)%p in qr)!=positive))
            fits |= (P & np.uint64(reject)) == 0
    bad[p] = ~fits
removed = np.zeros(len(P),dtype=bool)
marg = []
for S, primes in rows:
    present = reduce(or_, (contained(P,w) for w in placements([0,*S])))
    new = present & reduce(or_, (bad[p] for p in primes)) & ~removed
    marg.append(int(new.sum()))
    removed |= new
R = P[~removed]
print("reported sextuple sieve reproduced:",marg, "excluded digest:",digest(P[removed]))
print("remaining:",len(R),"digest:",digest(R))
np.savez(out/"pools.npz", prior=P, survivors=R)

cert = dict(json.loads((out/"ap.json").read_text()))
control = mask([0,3,7,15,21,30,35,39])
for tag,Z in (("prior",P),("survivors",R)):
    hit = np.zeros(len(Z),dtype=bool)
    scored = []
    for w,proof in cert.items():
        h = contained(Z,w)
        if h.any():
            scored.append((int(h.sum()),w,int(Z[np.flatnonzero(h)[0]])))
            hit |= h
    print(tag,"control:",int(contained(Z,control).sum()),"distinct excluded:",int(hit.sum()),
          "active witnesses:",len(scored),"top three:")
    for n,w,H in sorted(scored,reverse=True)[:3]:
        print(n, indices(w),cert[w],indices(H))
```
