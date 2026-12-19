```python
from itertools import combinations
from math import isqrt
from hashlib import sha256
import numpy as np

def mask(s):
    return sum(1 << i for i in s)

def placements(s):
    s = tuple(sorted(s))
    return sorted({mask(a+d*j for j in t)
                   for t in (s, tuple(s[-1]-j for j in s))
                   for d in range(1,56//s[-1]+1)
                   for a in range(57-d*s[-1])})

B = tuple(i for i in range(57) if isqrt(1+24*i)**2==1+24*i)
C = sorted(set(range(57))-set(B))
def choices(s,k):
    return np.fromiter((mask(t) for t in combinations(s,k)), dtype=np.uint64)
pool = np.concatenate([(choices(B,k)[:,None] | choices(C,13-k)).ravel()
                       for k in (10,11,12)])
print("benchmark, unfiltered pool:", B,len(pool),flush=True)

def forbid(a, ms):
    ok = np.ones(len(a),dtype=bool)
    for m in ms:
        ok &= (a & np.uint64(m)) != m
    return a[ok]

pool = forbid(pool, placements((0,1,2,3)))
print("after 4-AP:",len(pool),flush=True)
def bound(n):
    return sum(i<n for i in B)

if hasattr(np,"bitwise_count"):
    pc = np.bitwise_count
else:
    lut = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
    def pc(x):
        return lut[x.view(np.uint8).reshape(-1,8)].sum(axis=1,dtype=np.uint8)

# For each stride, only omit a bound if a larger block of the same
# stride inside the window implies it with the same upper bound.
short = []
for d in range(1,12):
    for n in range(6,min(51,56//d+1)+1):
        for a in range(57-(n-1)*d):
            if (n<51 and bound(n+1)==bound(n)
                    and (a>=d or a+n*d<57)):
                continue
            short.append((mask(a+j*d for j in range(n)),bound(n)))
for m,k in short:
    pool = pool[pc(pool & np.uint64(m))<=k]
print("after short bounds:",len(pool),flush=True)

old = [(0,1,2,31,53,55),(0,1,11,12,23,24),(0,2,24,26,53,55),
       (0,3,22,25,51,54),(0,1,3,13,53,54),(0,1,23,41,52,54),
       (0,1,2,12,53,55),(0,1,11,30,41,52)]
oldms = set(m for s in old for m in placements(s))
pool = forbid(pool,oldms)
def digest(a):
    return sha256(np.sort(a).astype("<u8").tobytes()).hexdigest()
print("old placements, regenerated pool, digest:",len(oldms),len(pool),
      digest(pool),flush=True)

rows = [
((2,13,18,31,53),(19,23)), ((2,13,18,41,53),(19,29,31)),
((2,13,27,41,53),(19,29,31)), ((2,13,31,41,53),(19,23)),
((2,13,18,48,53),(19,29,31)), ((1,12,22,51,53),(19,23)),
((1,22,35,40,53),(19,23,29)), ((2,13,18,31,52),(19,23)),
((2,13,31,46,53),(19,)), ((2,27,38,41,53),(23,29)),
((1,12,15,51,53),(23,29)), ((1,12,17,30,51),(19,23,31)),
((2,18,27,31,51),(19,)), ((5,22,35,40,53),(19,23,29)),
((2,27,31,48,53),(19,)), ((1,12,37,40,52),(19,23,29,31))]
def has_shape(a,s):
    occurs = np.zeros(len(a),dtype=bool)
    for m in placements(s):
        occurs |= (a & np.uint64(m))==m
    return occurs

bad = {}
full = (1<<57)-1
for p in (19,23,29,31):
    sq = {x*x%p for x in range(1,p)}
    passes = np.zeros(len(pool),dtype=bool)
    for c in (sq,set(range(1,p))-sq):
        for t in range(p):
            no = mask(i for i in range(57) if (t+i)%p not in c|{0})
            passes |= (pool & np.uint64(no))==0
    bad[p] = ~passes

removed = np.zeros(len(pool),dtype=bool)
marginals = []
for s,ps in rows:
    applies = has_shape(pool,(0,)+s) & np.logical_or.reduce([bad[p] for p in ps])
    marginals.append(int(np.count_nonzero(applies & ~removed)))
    removed |= applies
print("prior marginals, total, digest:",marginals,int(removed.sum()),
      digest(pool[removed]),flush=True)

S = (0,1,12,22,51,53)
hit = has_shape(pool,S)
k = pc(pool & np.uint64(mask(B)))
print("S placements:",len(placements(S)))
for j in (10,11,12):
    print("benchmark hits, pool, S total, S previously removed, S NEW:",
          j,*[np.count_nonzero(z & (k==j)) for z in
              [np.ones(len(pool),bool),hit,hit & removed,hit & ~removed]])
fresh = pool[hit & ~removed]
print("new total, digest, survivor count:",len(fresh),digest(fresh),
      np.count_nonzero(~(removed|hit)))
if len(fresh):
    print("first newly excluded mask:",[i for i in range(57)
                                        if int(fresh.min())>>i&1])
```
