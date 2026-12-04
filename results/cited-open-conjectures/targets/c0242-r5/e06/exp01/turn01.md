```python
from itertools import product
from functools import lru_cache
from collections import defaultdict, Counter
from bisect import bisect_right
from math import comb, isqrt
import base64, hashlib, zlib
import numpy as np

n = 8203
h = n // 2
T = (-1, 0, 1)
B = [1]
for k in range(h):
    B.append(-B[-1] * (n-k) // (k+1))
D = [b * (k*(k-n)//2) for k, b in enumerate(B)]
assert all(8*d == b*((n-2*k)**2-n*n) for k, (b,d) in enumerate(zip(B,D)))

def sparse(p):
    return [k for k in range(h+1) if B[k] % p or D[k] % p]

def key(p, ix, a):
    return (sum(B[k]*v for k,v in zip(ix,a)) % p,
            sum(D[k]*v for k,v in zip(ix,a)) % p)

i631 = sparse(631)
assert i631 == list(range(0,h+1,631))
a0 = {v[0] for v in product(T, repeat=len(i631)) if key(631,i631,v)==(0,0)}
assert a0 == {0}
lo, hi = tuple(range(6)), tuple(range(4099,4102))
assert sparse(4099) == list(lo+hi)
assert sparse(8191) == list(range(13))
assert sparse(2) == [0,1,2,3,8,9,10,11]
tail = defaultdict(list)
for v in product(T,repeat=3):
    tail[key(4099,hi,v)].append(v)
mid = defaultdict(list)
for v in product(T,repeat=7):
    mid[key(8191,range(6,13),v)].append(v)
seed = []
for v in product(T,repeat=6):
    if v[0] not in a0:
        continue
    for w in tail[key(4099,lo,tuple(-x for x in v))]:
        for u in mid[key(8191,lo,tuple(-x for x in v))]:
            seed.append((v+u,w))
s0 = [(v,w) for v,w in seed if key(2,range(13),v)[0]==0]
s1 = [(v,w) for v,w in s0 if key(2,range(13),v)[1]==0]
print("seed counts (three odd primes, then zeroth mod 2, then divided mod 2):",
      len(seed),len(s0),len(s1), "final",s1,flush=True)
assert s1 == [((0,)*13,(0,)*3)]

primes = [p for p in range(h+1,n+1)
          if all(p%d for d in range(2,isqrt(p)+1))]
assert all(8209%d for d in range(2,isqrt(8209)+1))

@lru_cache(None)
def tern(r):
    if r == 0:
        return np.empty((1,0),dtype=np.int8)
    prev = tern(r-1)
    out = np.empty((3*len(prev),r),dtype=np.int8)
    for i in range(3):
        part = out[i*len(prev):(i+1)*len(prev)]
        part[:,:-1] = prev
        part[:,-1] = i-1
    return out

# A cap defers the entire branch; it never certifies an empty join.
sidecap, outcap = 65000, 20000
def join(t,old,p,end):
    L = old.shape[1]
    r = end-t+1-L
    split = min(range(r+1),key=lambda j:max(len(old)*3**j,3**(r-j)))
    cost = max(len(old)*3**split,3**(r-split))
    if cost > sidecap:
        return None, ("side",r,len(old),cost)
    A, Z = tern(split),tern(r-split)
    W = np.array([(B[k]%p,D[k]%p) for k in range(t,end+1)],dtype=np.int64)
    x = ((old@W[:L])[:,None,:]+(A@W[L:L+split])[None,:,:]).reshape(-1,2)
    y = Z@W[L+split:]
    def packed(m):
        return (m[:,0]%p)*p + (m[:,1]%p)
    left,right = packed(-x),packed(y)
    order = np.argsort(right)
    right = right[order]
    low = np.searchsorted(right,left)
    count = np.searchsorted(right,left,side="right")-low
    nc = int(count.sum())
    if nc > outcap:
        return None, ("output",r,len(old),nc)
    if not nc:
        return np.empty((0,end-t+1),dtype=np.int8), None
    ids = np.repeat(np.arange(len(left)),count)
    offsets = np.arange(nc)-np.repeat(np.cumsum(count)-count,count)
    ans = np.concatenate((old[ids//len(A)],A[ids%len(A)],Z[order[low[ids]+offsets]]),axis=1)
    assert not np.any((ans@W)%p)
    return ans,None

depth = bytearray(h+1)
hard = []
complete = []
for t in range(13,4099):
    old = np.ones((1,1),dtype=np.int8)
    ps = primes[:bisect_right(primes,n-t)][::-1]+[8209]
    for j,p in enumerate(ps,1):
        end = min(4098,n-p) if p!=8209 else 4098
        old,err = join(t,old,p,end)
        if err:
            hard.append((t,j,p,*err))
            depth[t] = 255
            break
        if not len(old):
            depth[t] = j
            break
    else:
        hits = []
        for row in old.tolist():
            m = (sum(b*v for b,v in zip(B[t:],row)),sum(d*v for d,v in zip(D[t:],row)))
            if m == (0,0):
                hits.append(row)
        complete.append((t,len(old),hits))
        depth[t] = 254
print("first empty joins (0=seed, 254=integer stage, 255=deferred):",sorted(Counter(depth).items()))
print("deferred by stage:",sorted(Counter(v[1] for v in hard).items()))
print("deferred indices:",[v[0] for v in hard])
print("largest deferred joins:", sorted(hard,key=lambda v:v[-1],reverse=True)[:12])
print("integer stage:",complete)
print("depths zlib/base85:",base64.b85encode(zlib.compress(depth,9)).decode())
print("depths sha256:",hashlib.sha256(depth).hexdigest())
```
