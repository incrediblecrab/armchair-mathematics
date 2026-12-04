```python
from math import comb, isqrt
from collections import defaultdict
import numpy as np

n, m = 8281, 8278
def primes(a,b):
    return [s for s in range(a,b+1) if s>=2 and all(s%d for d in range(2,isqrt(s)+1))]
def interval(a,b):
    return ((1 << (b-a+1))-1) << a
def band(s):
    a,r = divmod(m,s)
    assert r+3 < s
    return sum(interval(i*s,i*s+r+3) for i in range(a+1))
def indices(x):
    while x:
        bit = x & -x
        yield bit.bit_length()-1
        x ^= bit
def runs(xs):
    ans = []
    for k in sorted(xs):
        if ans and ans[-1][1]+1 == k:
            ans[-1] = (ans[-1][0],k)
        else:
            ans.append((k,k))
    return ans

assigned = interval(0,135) | interval(4073,4208) | interval(8146,8281)
states = [frozenset()]
def schedule():
    known = assigned
    for cp,ep,cprev,eprev in [(3989,7963,4073,8146),(3889,7759,3989,7963),
                               (3307,None,3889,7759)]:
        pool = {s:band(s) for s in primes(cp,cprev-1)+primes((ep or 6614)+1,eprev-1)}
        while cp in pool:
            s = min(pool,key=lambda p:((pool[p]&~known).bit_count(),-p))
            B = pool.pop(s)
            yield s,(B&~known).bit_count()
            known |= B
        if ep:
            B = band(ep)
            yield ep,(B&~known).bit_count()
            known |= B

plan = list(schedule())
print("Geometric forecast only; joins with >46 new columns:",
      [(p,c) for p,c in plan if c>46],flush=True)

rep = 0x0001000100010001
def pack(v):
    return sum(int(z) << (16*i) for i,z in enumerate(v))
def add(x,y,s):
    z = x+y
    flags = ((z+np.uint64((32768-s)*rep)) & np.uint64(32768*rep)) >> np.uint64(15)
    return z-flags*np.uint64(s)
def subs(keys,s):
    arr = np.empty(1 << len(keys),np.uint64)
    arr[0] = 0
    for i,c in enumerate(keys):
        d = 1 << i
        arr[d:2*d] = add(arr[:d],np.uint64(c),s)
    return arr
def decode(mask,ids):
    return frozenset(ids[i] for i in indices(int(mask)))

def join(s):
    global states,assigned
    B = band(s)
    a,r = divmod(m,s)
    small = [(-1)**i * comb(r,i) % s for i in range(r+1)]
    large = [(-1)**j * comb(a,j) % s for j in range(a+1)]
    def coeff(i):
        j,v = divmod(i,s)
        return large[j]*small[v]%s if 0<=j<=a and v<=r else 0
    cols = {k:tuple(coeff(k-u) for u in range(4)) for k in indices(B)}
    new = list(indices(B & ~assigned))
    groups = defaultdict(list)
    for st in states:
        groups[pack(tuple(-sum(cols[k][u] for k in st if k in cols)%s
                          for u in range(4)))].append(st)
    mid = min(len(new),24,(len(new)+(len(groups)-1).bit_length())//2)
    L,R = new[:mid],new[mid:]
    def pos(ids):
        return [pack(cols[k]) for k in ids]
    def neg(ids):
        return [pack(tuple(-v%s for v in cols[k])) for k in ids]

    ordered = subs(pos(L),s)
    ordered.sort()
    cb = min(17,len(R))
    low = subs(neg(R[:cb]),s)
    high = subs(neg(R[cb:]),s)
    hits = defaultdict(list)
    for off in groups:
        for j,h in enumerate(add(high,np.uint64(off),s)):
            targets = add(low,h,s)
            perm = np.argsort(targets) if len(ordered)>100000 else None
            query = targets if perm is None else targets[perm]
            ix = np.searchsorted(ordered,query)
            np.minimum(ix,len(ordered)-1,out=ix)
            for i in np.flatnonzero(ordered[ix] == query):
                mask = int(i if perm is None else perm[i]) | (j << cb)
                hits[int(query[i])].append((off,mask))
    del ordered
    # Invert only matching left keys; preserve every label even for duplicate sums.
    split = mid//2
    table = defaultdict(list)
    for i,k in enumerate(subs(pos(L[:split]),s)):
        table[int(k)].append(i)
    back = subs(neg(L[split:]),s)
    result = []
    for key,pairs in hits.items():
        masks = [i | (j<<split) for j,k in enumerate(add(back,np.uint64(key),s))
                 for i in table.get(int(k),())]
        assert masks
        for off,rm in pairs:
            right = decode(rm,R)
            for lm in masks:
                part = right | decode(lm,L)
                result.extend(st | part for st in groups[off])
    assert frozenset() in result
    assert len(result)==len(set(result))
    states,assigned = result,assigned|B
    print(s,"new",len(new),"labeled matches",len(states),
          "occupied folded",runs({min(k,n-k) for st in states for k in st})[:16],flush=True)

for s,c in plan:
    if c>49 or len(states)>10000:
        print("next join",s,"new",c,flush=True)
        break
    join(s)
print("assigned:",runs(indices(assigned)),"state count:",len(states),
      "nonempty examples:",[sorted(st) for st in states if st][:4],flush=True)
```
