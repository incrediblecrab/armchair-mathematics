```python
from math import comb, isqrt
from collections import defaultdict
import numpy as np

n, m = 8281, 8278
def prime(s):
    return s > 1 and all(s % d for d in range(2, isqrt(s)+1))
def band(s):
    a, r = divmod(m, s)
    assert a < s and r+3 < s
    return sum(((1 << (r+4))-1) << (j*s) for j in range(a+1))
def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b
def runs(ks):
    result = []
    for k in sorted(ks):
        if result and result[-1][1]+1 == k:
            result[-1] = (result[-1][0],k)
        else:
            result.append((k,k))
    return result

rep = 0x0001000100010001
def pack(v):
    return sum(int(z) << (16*i) for i,z in enumerate(v))
def add(x,y,s):
    z = x+y
    flags = ((z+np.uint64((32768-s)*rep)) & np.uint64(32768*rep)) >> np.uint64(15)
    return z-flags*np.uint64(s)
def subs(keys,s):
    out = np.empty(1 << len(keys),np.uint64)
    out[0] = 0
    size = 1
    for key in keys:
        out[size:2*size] = add(out[:size],np.uint64(key),s)
        size *= 2
    return out
def decode(mask,ids):
    return frozenset(ids[i] for i in indices(int(mask)))

# Turn 1 showed these columns are all zero, up to complement.
assigned = sum(1 << k for k in (*range(45),*range(4127,4155),*range(8237,n+1)))
states = [frozenset()]
def join(s, B):
    global states, assigned
    a,r = divmod(m,s)
    low = [(-1)**i * comb(r,i) % s for i in range(r+1)]
    high = [(-1)**j * comb(a,j) % s for j in range(a+1)]
    def coeff(i):
        j,v = divmod(i,s)
        return high[j]*low[v] % s if 0 <= j <= a and v <= r else 0
    cols = {k:tuple(coeff(k-u) for u in range(4)) for k in indices(B)}
    ids = list(indices(B & ~assigned))
    groups = defaultdict(list)
    for st in states:
        off = tuple(-sum(cols[k][u] for k in st if k in cols) % s for u in range(4))
        groups[pack(off)].append(st)
    mid = min(len(ids), (len(ids)+(len(groups)-1).bit_length())//2, 22)
    L,R = ids[:mid],ids[mid:]
    left = subs([pack(cols[k]) for k in L],s)
    perm = np.argsort(left,kind="stable")
    ordered = left[perm]
    del left
    right = subs([pack(tuple(-v%s for v in cols[k])) for k in R],s)
    result = []
    for off,group in groups.items():
        for start in range(0,len(right),65536):
            target = add(right[start:start+65536],np.uint64(off),s)
            lo = np.searchsorted(ordered,target)
            wi = np.flatnonzero(ordered[np.minimum(lo,len(ordered)-1)] == target)
            for i in wi:
                j = int(lo[i])
                part = decode(start+int(i),R)
                while j < len(ordered) and ordered[j] == target[i]:
                    bits = part | decode(perm[j],L)
                    result.extend(st | bits for st in group)
                    j += 1
    states = result
    assigned |= B
    assert states and frozenset() in states
    print(s, "new",len(ids),"offsets",len(groups),"labeled matches",len(states),
          "possible occupied folded indices on assigned bits",
          runs({min(k,n-k) for st in states for k in st})[:16],flush=True)

for central,edge,prevcentral,prevedge in [(3989,7963,4127,8237),(3889,7759,3989,7963)]:
    pool = {s:band(s) for s in (*range(central,prevcentral),*range(edge+1,prevedge))
            if prime(s)}
    while central in pool:
        s = min(pool,key=lambda p:((pool[p] & ~assigned).bit_count(),-p))
        cost = (pool[s] & ~assigned).bit_count()
        if cost > 44:
            print("larger join needed:",sorted(((B & ~assigned).bit_count(),p) for p,B in pool.items())[:12])
            break
        join(s,pool.pop(s))
    if central in pool:
        break
    join(edge,band(edge))
print("assigned intervals:",runs(indices(assigned)))
print("labeled states:",len(states),"nonempty examples:",[sorted(st) for st in states if st][:3])
```
