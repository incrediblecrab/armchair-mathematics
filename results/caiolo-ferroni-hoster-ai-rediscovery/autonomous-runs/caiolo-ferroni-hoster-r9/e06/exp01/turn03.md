```python
from itertools import permutations
from functools import lru_cache, reduce
from operator import xor
from math import comb
from collections import Counter
import time
import numpy as np

START = 0
clock = time.monotonic
begin = clock()

def bits(a):
    return [h for h in range(8) if a >> h & 1]

def wheel(a):
    parent = list(range(5))
    def root(u):
        while parent[u] != u:
            u = parent[u]
        return u
    rank = 0
    for j in bits(a):
        u, v = (4, j) if j < 4 else (j-4, (j-3) % 4)
        u, v = root(u), root(v)
        if u != v:
            parent[u] = v
            rank += 1
    return rank

W = np.array([wheel(a) for a in range(256)], dtype=np.int16)
quart = [a for a in range(256) if a.bit_count() == 4]
v0 = [(3 << (2*i)) | (3 << (2*j)) for j in range(4) for i in range(j) if (i,j) != (2,3)]
f0 = [a for a in quart if reduce(xor, bits(a)) == 0]
pp = np.array(list(permutations(range(8))), dtype=np.uint8)
img = np.zeros((len(pp),256), dtype=np.uint8)
for h in range(8):
    img[:,1<<h:2<<h] = img[:,:1<<h] | (np.uint8(1) << pp[:,h,None])
aut = img[np.all(W[img] == W, axis=1)]

def catalog(sets):
    rows, first = np.unique(np.sort(img[:,sets], axis=1), axis=0, return_index=True)
    keys = [tuple(map(int,row)) for row in rows]
    lookup = {s:i for i,s in enumerate(keys)}
    act = [[lookup[tuple(sorted(g[row]))] for row in rows] for g in aut]
    return keys, [tuple(map(int,np.argsort(p))) for p in pp[first]], np.array(act)

vk, vp, va = catalog(v0)
fk, fp, fa = catalog(f0)
seen, reps = set(), []
for i in range(len(vk)):
    for j in range(len(fk)):
        if (i,j) not in seen:
            orbit = set(zip(va[:,i].tolist(),fa[:,j].tolist()))
            seen.update(orbit)
            reps.append((i,j,len(orbit)))
assert len(seen) == 630*30 and len(reps) == 2460
print("joint orbits", sorted(Counter(o for i,j,o in reps).items()), flush=True)
baseline = W + np.array([2*min(4,a.bit_count()) for a in range(256)])
def rho(i,j):
    r = baseline.copy()
    r[list(vk[i])] -= 1
    r[list(fk[j])] -= 1
    return tuple(map(int,r))

@lru_cache(None)
def geom(n,I):
    inside = bits(I)
    outside = [h for h in range(n) if not I>>h & 1]
    sub = [0]
    for h in inside:
        sub += [a | (1 << h) for a in sub]
    def embed(indices):
        v = np.array([0], dtype=np.int32)
        for h in indices:
            v = (v[:,None] + (3**(n-1-h))*np.arange(3,dtype=np.int32)).ravel()
        return v
    return tuple(sub), embed(inside), embed(outside), outside

@lru_cache(None)
def sums(k):
    if not k:
        return np.array([0],dtype=np.int8)
    return (sums(k-1)[:,None]+np.arange(3,dtype=np.int8)).ravel()

@lru_cache(None)
def constant_rank(k,R):
    return np.broadcast_to(np.array(R,dtype=np.int8),(3,)*k)

def groups(r):
    n = len(r).bit_length()-1
    full = (1<<n)-1
    R = r[-1]
    ranks = {full:constant_rank(0,R)}
    for I in range(full-1,-1,-1):
        if r[I] == R:
            ranks[I] = constant_rank(n-I.bit_count(),R)
            continue
        sub, ai, ao, ext = geom(n,I)
        shape = (3,)*len(ext)
        forced = np.full(shape,R,dtype=np.int8)
        for q,h in enumerate(ext):
            np.minimum(forced,np.expand_dims(ranks[I|1<<h],q),out=forced)
        svec = sums(len(ext))
        base = r[I] + svec.reshape(shape)
        ranks[I] = np.minimum(base,forced)
        valid = (base < forced).ravel()
        if not valid.any():
            continue
        rr = tuple(r[a] for a in sub)
        for s in np.unique(svec[valid]):
            yield rr, int(s), ao[valid & (svec==s),None]+ai

@lru_cache(None)
def small_groups(r):
    return tuple(groups(r))

B = [(1,), (1,)]
for h in range(2,13):
    p = list(B[-1])+[0]
    for q,c in enumerate(B[-2]):
        p[q+1] -= c
    while p[-1] == 0:
        p.pop()
    B.append(tuple(p))

def mul(a,b,scale):
    y = a*(scale*b[0])
    for q in range(1,len(b)):
        y[:,q:] += a[:,:-q]*(scale*b[q])
    return y

@lru_cache(None)
def aug(r,c):
    # Q^{-1} on the full-block restriction with c additional coloops.
    n = len(r).bit_length()-1
    R = r[-1]+c
    a = np.zeros((3**n,6),dtype=object)
    if R == 0:
        a[0,0] = 1
        return a
    for d in range(c):
        h = c-d
        a += mul(aug(r,d),B[h],(-1)**(h+1)*comb(c,d))
    for rr,s,addr in small_groups(r):
        loc = 0
        for d in range(c+1):
            h = R-rr[-1]-s-d
            assert h > 0
            loc = loc+mul(aug(rr,s+d),B[h],(-1)**(h+1)*comb(c,d))
        a[addr] += loc
    return a

LIM = (1<<63)-1
@lru_cache(None)
def contribution(rr,s):
    h = 12-rr[-1]-s
    a = mul(aug(rr,s),B[h-1],(-1)**(h+1))
    # For any row there is at most one addition per full-block set I.
    assert 256*int(np.max(np.abs(a))) <= LIM
    return a.astype(np.int64)

D = np.array([[int(k==0),-(-1)**k*68**(5-k),(-1)**k*12**(5-k),
               -(-1)**k*3**(5-k),(-1)**k,int(k==5)] for k in range(6)],dtype=np.int64)
Dabs = np.abs(D).astype(object)

def expansion(r):
    a = np.zeros((6561,6),dtype=np.int64)
    for rr,s,addr in groups(r):
        a[addr] += contribution(rr,s)
    a = a.reshape((3,)*8+(6,))
    for h in range(8):
        if 7*max(abs(int(a.min())),abs(int(a.max()))) > LIM:
            a = a.astype(object)
        v = np.moveaxis(a,h,0)
        v[0] += 3*(v[1]+v[2])
        v[1] += 3*v[2]
    return a.reshape(-1,6)

def separators(p):
    bounds = np.maximum(np.abs(p.min(axis=0).astype(object)),np.abs(p.max(axis=0).astype(object)))
    if max(bounds@Dabs) > LIM:
        return p.astype(object)@D
    return p@D

def actual(p,m):
    wt = np.array([1],dtype=object)
    for size in m:
        wt = np.outer(wt,[comb(size-3,k) for k in range(3)]).ravel()
    return (wt@p).tolist()

def to_H(g):
    return [sum(c*comb(11-2*k,j-k) for k,c in enumerate(g) if 0<=j-k<=11-2*k)
            for j in range(12)]

def direct(r,m):
    # Independent top-column solve on flat count vectors (0,1,2,full)^8.
    rank = np.array([r[sum(((p>>(7-h))&1)<<h for h in range(8))]
                     for p in range(256)],dtype=np.int32).reshape((2,)*8)
    for h,size in enumerate(m):
        u,v = np.moveaxis(rank,h,0)
        rank = np.stack([np.minimum(u+b,v) for b in (0,1,2,size)],axis=h)
    flat = np.ones(rank.shape,dtype=bool)
    for h in range(8):
        f = np.moveaxis(flat,h,0)
        a = np.moveaxis(rank,h,0)
        f[:3] &= a[:3] < a[1:]
    ix = [np.flatnonzero((flat & (rank==i)).ravel()) for i in range(13)]
    H = np.zeros((4**8,13),dtype=object)
    for i,inds in enumerate(ix):
        H[inds,12-i] = (-1)**(12-i)
    for j in range(12,0,-1):
        width = 13-j
        u = np.zeros((4**8,width),dtype=object)
        u[ix[j]] = H[ix[j],:width]
        U = u.reshape((4,)*8+(width,))
        for h,size in enumerate(m):
            v = np.moveaxis(U,h,0)
            v[0] += size*v[1]+comb(size,2)*v[2]+v[3]
            v[1] += (size-1)*v[2]+v[3]
            v[2] += v[3]
        for i in range(j):
            d = j-i
            vals = u[ix[i]]*((-1)**(d+1))
            for shift in range(d+1):
                H[ix[i],shift:shift+width] += vals
    ans = H[0].tolist()
    assert ans[-1] == 0 and ans[:-1] == ans[-2::-1]
    return ans[:-1]

w4 = {a for a in quart if W[a]<4}
def overlap(ij):
    i,j,_ = ij
    v,f = set(vk[i]),set(fk[j])
    return len(w4&v&f), len(w4&v)+len(w4&f)+len(v&f)

hi = max(reps,key=overlap)
lo = min(reps,key=overlap)
i,j,_ = hi
intersection = min(w4 & set(vk[i]) & set(fk[j]))
cases = [(hi,(3,)*8),(hi,tuple(5+h if intersection>>h&1 else 3 for h in range(8))),
         (lo,(3,4,5,6,7,8,9,10))]
for (i,j,o),m in cases:
    r = rho(i,j)
    p = expansion(r)
    g = actual(p,m)
    H = direct(r,m)
    assert to_H(g) == H, (i,j,m,g,H)
    print("QH=Z",i,j,"pi",vp[i],"sigma",fp[j],"overlap",overlap((i,j,o)),
          "sizes",m,"gamma",g,flush=True)
    if m == (3,)*8:
        print("base H",H,flush=True)

lowD,lowBase,highBase = [None]*3
nonzero = weight = failures = 0
for it in range(START,len(reps)):
    i,j,o = reps[it]
    p = expansion(rho(i,j))
    d = separators(p)
    nz = np.any(p!=0,axis=1)
    low = list(map(int,d[nz].min(axis=0)))
    base = list(map(int,d[0]))
    if min(low)<0 or min(base)<=0:
        failures += 1
        if failures<=10:
            print("FILTER MISS",it,i,j,vp[i],fp[j],low,base,flush=True)
    lowD = low if lowD is None else list(map(min,lowD,low))
    lowBase = base if lowBase is None else list(map(min,lowBase,base))
    highBase = base if highBase is None else list(map(max,highBase,base))
    nonzero += int(nz.sum())
    weight += o
    elapsed = clock()-begin
    if (it+1)%500 == 0:
        print("through",it+1,"seconds",round(elapsed,1),"misses",failures,flush=True)
    if elapsed>260:
        break
print("SUMMARY [start,end)",START,it+1,"of",len(reps),"labeled pairs",weight,
      "nonzero rows",nonzero,"misses",failures,"min D",lowD,"base min",lowBase,
      "base max",highBase,"seconds",round(clock()-begin,1),flush=True)
```
