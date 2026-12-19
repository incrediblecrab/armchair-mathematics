```python
import itertools as it
import math
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np

T = math.comb(17, 9)
perms = [(a*np.arange(9)+b) % 9 for a in (1,2,4,5,7,8) for b in range(9)]
weights = 10**np.arange(8,-1,-1, dtype=np.int32)
bars = it.combinations(range(25),8)
parts = []
while block := list(it.islice(bars,40000)):
    h = np.diff(np.array(block,dtype=np.int16), axis=1,
                prepend=np.int16(-1), append=np.int16(25))-1
    m = h.max(axis=1)
    h = h[(m<=9) & (h[:,0]==m)]
    code = h @ weights
    for p in perms[1:]:
        keep = (h[:,p] @ weights) <= code
        h, code = h[keep], code[keep]
    parts.append(h)
H = np.concatenate(parts)
scores = []
for h in np.array_split(H, 20):
    dp = np.zeros((len(h),10,9), dtype=np.int32)
    dp[:,0,0] = 1
    for j in range(9):
        for k in range(1,int(h[:,j].max())+1):
            ix = np.flatnonzero(h[:,j]>=k)
            dp[ix,1:] += np.roll(dp[ix,:-1],j,axis=2)
    assert np.all(dp[:,9].sum(axis=1)==T)
    scores.extend((9*dp[:,9,0]-2*dp[:,9,::3].sum(axis=1)).tolist())
H = [tuple(map(int,h)) for h in H]
R = [math.prod(math.comb(9,c) for c in h) for h in H]
order = sorted((i for i,s in enumerate(scores) if s<=6077),
               key=lambda i:(R[i],tuple(-v for v in H[i])))
assert (len(H),len(order))==(19120,1607)

def blocks(h):
    return tuple(sorted((tuple(sorted(h[j::3],reverse=True)) for j in range(3)),
                        key=lambda r:(sum(r),r)))
shapes, related = {}, defaultdict(dict)
for h,s in zip(H,scores):
    t = tuple(sorted(h,reverse=True))
    shapes[t] = min(shapes.get(t,s),s)
    b = blocks(h)
    d = related[tuple(map(sum,b))]
    d[b] = min(d.get(b,s),s)
shape_opts = sorted((s,tuple(it.accumulate(t))) for t,s in shapes.items())
rel_opts = {k:sorted((s,b) for b,s in d.items()) for k,d in related.items()}

def bounds(row,cap):
    return tuple(sum(min(x,cap*j) for x in row) for j in range(1,len(row)+1))
@lru_cache(None)
def transverse(t):
    lim = bounds(t,1)
    return next(s for s,q in shape_opts if all(x<=y for x,y in zip(q,lim)))
@lru_cache(None)
def near(b):
    key = tuple(map(sum,b))
    lim = [bounds(r,3) for r in b]
    for s,bs in rel_opts[key]:
        if any(all(sum(row)==key[j] and
                   all(x<=y for x,y in zip(it.accumulate(row),lim[j]))
                   for j,row in enumerate(p)) for p in set(it.permutations(bs))):
            return s
    raise AssertionError(b)

def rot(m,j):
    return ((m<<j)|(m>>(9-j))) & 511
canon = [min(rot(m,j) for j in range(9)) for m in range(512)]
@lru_cache(None)
def plus(a,b):
    v = 0
    while b:
        bit = b & -b
        v |= rot(a,bit.bit_length()-1)
        b -= bit
    return canon[v]

opts = defaultdict(set)
for c in range(10):
    for row in it.combinations(range(9),c):
        for k in range(c+1):
            mask = 0
            for pick in it.combinations(row,k):
                mask |= 1 << (sum(pick)%9)
            opts[c,k].add(canon[mask])
inc = {key:(min(m.bit_count() for m in o)-1,
            min(((m|(m>>3)|(m>>6))&7).bit_count() for m in o)-1)
       for key,o in opts.items()}

def kneser(h):
    states = {(0,0,0):0}
    for j,c in enumerate(h):
        if not c:
            continue
        nd = {}
        for (z,l,b),a in states.items():
            for k in range(min(c,9-l)+1):
                u,v = inc[c,k]
                key = ((z+j*k)%9,l+k,min(2,b+v))
                nd[key] = max(nd.get(key,-1), a+u)
        states = nd
    return states.get((0,9,2),-1)>=8

@lru_cache(None)
def expand(ms,c,k):
    return tuple(sorted({plus(m,q) for m in ms for q in opts[c,k]}-{511}))
def all_sums_occupancy(h):
    # For one occupancy, drop sums that are already full. The empty
    # tuple means every assignment gives all nine horizontal residues.
    states = {(0,0,(1,))}
    for j,c in enumerate(h):
        if c:
            states = {((z+j*k)%9,l+k,expand(ms,c,k))
                      for z,l,ms in states for k in range(min(c,9-l)+1)}
    return (0,9,()) in states

out = Counter()
remain = []
for i in order:
    h,s = H[i],scores[i]
    a,b = transverse(tuple(sorted(h,reverse=True))),near(blocks(h))
    if s+9*a+2*b>3*T:
        reason = "independent score minima"
    elif 9 in h:
        reason = "full row"
    elif kneser(h):
        reason = "Kneser occupancy"
    elif all_sums_occupancy(h):
        reason = "exact universal occupancy"
    else:
        reason = "branch"
        remain.append(i)
    out[reason,h[0]] += 1
print("root results:", sorted(out.items()))
print("remaining:",len(remain),"first 50 by realizations (h,score,realizations):")
for i in remain[:50]:
    print("".join(map(str,H[i])),scores[i],R[i])
```
