```python
from math import comb
from time import monotonic
from sympy import primerange
import numpy as np

n = 8276
Z = set(range(131)) | set(range(4073,4204)) | set(range(8146,8277)) | {2069,6207}
P = set(map(int,primerange(3299,4073))) | set(map(int,primerange(6599,8146)))
start = monotonic()

def blocks(S):
    out = []
    for k in sorted(S):
        if out and out[-1][1]+1 == k:
            out[-1] = (out[-1][0],k)
        else:
            out.append((k,k))
    return out

def bands(p):
    a,r = divmod(n-3,p)
    return [(j*p,j*p+r+3) for j in range(a+1)]

def choices(P,Z):
    pref = np.ones(n+2,dtype=np.int32)
    pref[0] = 0
    pref[np.fromiter((k+1 for k in Z),dtype=np.int32)] = 0
    np.cumsum(pref,out=pref)
    return sorted((sum(int(pref[v+1]-pref[u]) for u,v in bands(p)),-p) for p in P)

# Forecast only: locating expensive prime gaps does not force any bits.
sim,rem = Z.copy(),P.copy()
hard = []
while rem:
    count,mp = choices(rem,sim)[0]
    p = -mp
    rem.remove(p)
    if count >= 46:
        hard.append((p,count))
    for u,v in bands(p):
        sim.update(range(u,v+1))
print("optimistic bottlenecks (prime, unknown bits):",hard,flush=True)

rep = sum(1<<(16*j) for j in range(4))
hi = np.uint64(32768*rep)
def pack(v):
    return sum(int(x)<<(16*j) for j,x in enumerate(v))

def solve(p,ks):
    a,r = divmod(n-3,p)
    c = [1]
    for i in range(1,r+1):
        c.append(-c[-1]*(r-i+1)*pow(i,-1,p)%p)
    cols = []
    for k in ks:
        j,i = divmod(k,p)
        f = (-1)**j*comb(a,j)
        cols.append(tuple(f*c[i-t]%p if 0<=i-t<=r else 0 for t in range(4)))
    bias = np.uint64((32768-p)*rep)
    pp = np.uint64(p)
    def add(x,y):
        s = x+y
        return s-(((s+bias)&hi)>>np.uint64(15))*pp
    def sums(vs):
        out = np.empty(1<<len(vs),dtype=np.uint64)
        out[0] = 0
        for i,v in enumerate(vs):
            h = 1<<i
            out[h:2*h] = add(out[:h],np.uint64(v))
        return out
    def pieces(vs,chunkbits):
        b = min(len(vs),chunkbits)
        low = sums(vs[:b])
        for j,y in enumerate(sums(vs[b:])):
            yield j<<b, add(low,y) if j else low

    h = min(23,len(ks)//2)
    lcols = [pack(v) for v in cols[:h]]
    rcols = [pack(tuple(-x%p for x in v)) for v in cols[h:]]
    L = sums(lcols)
    L.sort()
    matched = set()
    right_or = total = 0
    for base,R in pieces(rcols,18):
        # Sorting the queries makes searches in the large table more local.
        perm = R.argsort()
        rr = R[perm]
        lo = L.searchsorted(rr)
        hit = np.flatnonzero((lo<len(L)) & (L[np.minimum(lo,len(L)-1)]==rr))
        if hit.size:
            keys = rr[hit]
            total += int(np.sum(L.searchsorted(keys,side="right")-lo[hit]))
            right_or |= base | int(np.bitwise_or.reduce(perm[hit]))
            matched.update(map(int,keys))
    assert total >= 1 and 0 in matched
    if total == 1:
        return total,set(ks)
    del L
    keys = np.array(sorted(matched),dtype=np.uint64)
    left_or = 0
    for base,V in pieces(lcols,18):
        hit = np.flatnonzero(np.isin(V,keys))
        if hit.size:
            left_or |= base | int(np.bitwise_or.reduce(hit))
    used = left_or | (right_or<<h)
    return total,{k for j,k in enumerate(ks) if not (used>>j)&1}

tested = {}
history = []
while monotonic()-start < 215:
    nexts = [(u,mp) for u,mp in choices(P,Z) if u and tested.get(-mp)!=u]
    if not nexts or nexts[0][0]>50:
        break
    count,mp = nexts[0]
    p = -mp
    ks = [k for u,v in bands(p) for k in range(u,v+1) if k not in Z]
    assert count==len(ks)==len(set(ks))
    total,new = solve(p,ks)
    tested[p] = count
    Z.update(new)
    history.append((p,count,total,len(new)))
    if count>=42 or total!=1:
        print("prime, unknowns, lifts, forced zeros:",history[-1],flush=True)

print("completed joins:",history)
print("certified zero blocks:",blocks(Z))
print("next joins:",[(u,-mp) for u,mp in choices(P,Z) if u and tested.get(-mp)!=u][:10])
```
