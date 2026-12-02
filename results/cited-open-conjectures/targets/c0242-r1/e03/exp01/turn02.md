```python
from math import comb
from collections import defaultdict
from shutil import which
from time import monotonic
import numpy as np
from sympy import primerange

P = set(map(int, primerange(2, 8502)))
H = {}
for p in P:
    h = p
    while h <= 8500:
        H[h] = p
        h *= p

def shells(n):
    return sorted((h for h in H if n < 2*h and h <= n-3), reverse=True)

U = np.uint64
lane = sum(1 << (16*j) for j in range(4))
def pack(x):
    return sum(int(a) << (16*j) for j,a in enumerate(x))

def add(x, y, p):
    z = x + y
    flags = ((z + U((32768-p)*lane)) >> U(15)) & U(lane)
    return z - U(p)*flags

def table(cols, p):
    v = np.empty(1 << len(cols), dtype=np.uint64)
    v[0] = 0
    k = 1
    for col in cols:
        v[k:2*k] = add(v[:k], U(pack(col)), p)
        k *= 2
    return v

def sig(mask, cols, p):
    v = [0]*4
    while mask:
        bit = mask & -mask
        col = cols[bit.bit_length()-1]
        for j in range(4):
            v[j] += col[j]
        mask ^= bit
    return tuple(x%p for x in v)

def join(n, h, w0, parents):
    p = H[h]
    r = n-3-h
    w = r+4
    g = w-w0
    if g > 20:
        return None, f"gap {g}"
    b = [(-1)**i * comb(r,i) % p for i in range(r+1)]
    cols = [tuple(b[j-s] if 0 <= j-s <= r else 0 for s in range(4))
            for j in range(w)]
    groups = defaultdict(list)
    la, rb = {}, {}
    for L,R in parents:
        if L not in la:
            la[L] = sig(L, cols, p)
        if R not in rb:
            rb[R] = sig(R, cols[g:], p)
        key = pack([(y-x)%p for x,y in zip(la[L],rb[R])])
        groups[key].append((L,R))
    N = 1 << g
    if len(groups)*N > 25_000_000:
        return None, f"{len(groups)} offsets x 2^{g} probes"
    left = table(cols[w0:],p)
    order = np.argsort(left)
    left = left[order]
    right = table(cols[:g],p)
    keys = list(groups)
    out = []
    batch = max(1,100_000//N)
    for i in range(0,len(keys),batch):
        ds = np.array(keys[i:i+batch],dtype=np.uint64)
        q = add(ds[:,None],right[None,:],p).ravel()
        lo = np.searchsorted(left,q)
        ix = np.flatnonzero(left[np.minimum(lo,N-1)] == q)
        hi = np.searchsorted(left,q[ix],side='right')
        for k,end in zip(ix.tolist(),hi.tolist()):
            j,bm = divmod(k,N)
            ps = groups[keys[i+j]]
            if len(out)+(end-int(lo[k]))*len(ps)>200_000:
                return None, "more than 200000 matches"
            for ai in range(int(lo[k]),end):
                am = int(order[ai]) << w0
                out.extend((L|am,(R<<g)|bm) for L,R in ps)
    assert (0,0) in out
    return out, None

print("compiled backend availability:", {x:bool(which(x)) for x in ('c++','g++','clang++')})
for n in (8194,8195,8240,8241,8246,8247,8248,8249,8250,8251):
    assert not P.intersection(range(n-2,n+2))
    w = 1
    parents = [(0,0),(0,1)]
    log = []
    for h in shells(n):
        new, why = join(n,h,w,parents)
        if new is None:
            break
        w,parents = n+1-h,new
        log.append((h,len(new)))
    print("n",n,"(completed h,count)",log,"blocked",h,why,"center",n+1-2*w,flush=True)
    if len(parents)<=8:
        print("  exact masks (left and right both in increasing index order):",
              [(hex(L),hex(R)) for L,R in parents],flush=True)

hs = shells(8194)
print("large gaps on entire 8194 grid:",
      [(a,b,a-b) for a,b in zip(hs,hs[1:]) if a-b>=22])
print("last shell",hs[-1],"center left",2*hs[-1]-8194-1)
```
