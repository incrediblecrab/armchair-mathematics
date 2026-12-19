```python
from bisect import bisect_left
from collections import Counter
from hashlib import sha256
from itertools import product
from math import comb
from time import monotonic

import numpy as np
from sympy import primerange

n, H = 8201, 4100
B = [1]
for k in range(H):
    B.append(-B[-1] * (n-k) // (k+1))
C = [b * (n-2*k)**2 for k, b in enumerate(B)]

# Verify the sparse Lucas rows against both actual moment rows, at every index.
for p, r, s in [(911, 9, 2), (1171, 7, 4), (4099, 2, 3), (8191, 1, 10)]:
    for k in range(H+1):
        j, i = divmod(k, p)
        b = (-1)**(j+i) * comb(r, j) * comb(s, i) if i <= s else 0
        assert (B[k]-b) % p == (C[k]-b*(s-2*i)**2) % p == 0

w9 = [(-1)**j * comb(9,j) for j in range(5)]
w7 = [(-1)**j * comb(7,j) for j in range(4)]
assert 2*sum(map(abs,w9)) == 512 < 911 and all(x%3 == 0 for x in w9[1:])
assert 4*sum(map(abs,w7)) == 256 < 1171 and all(x%7 == 0 for x in w7[1:])
# At 911 the rows are U-2V,4U; at 1171 they are X-4Y+6Z,16(X-Y).
# Separating, lifting by the bounds, and reducing mod 3 and mod 7:
small = [a for a in product((-1,0,1), repeat=5)
         if (a[0]+a[2])%3 == a[1]%3 == 0
         and (a[0]+a[4]-a[1]-a[3])%7 == (a[1]+a[3]-2*a[2])%7 == 0]
assert small == [(0,)*5]
seeds = []
for tail in product((-1,0,1), repeat=6):
    a = small[0]+tail
    if sum(B[k]*v for k,v in enumerate(a))%8191 == 0 and \
       sum(C[k]*v for k,v in enumerate(a))%8191 == 0:
        seeds.append(a)
assert seeds == [(0,)*11]
ends = [(x,y) for x,y in product((-1,0,1),repeat=2)
        if (B[4099]*x+B[4100]*y)%4099 == (C[4099]*x+C[4100]*y)%4099 == 0]
assert ends == [(0,0)]
print("Verified zero seeds: 0..10,4099,4100", flush=True)

T = 4098
stages = [(n-p,p) for p in reversed(list(primerange(H+1,n-10)))]
stages.append((T,8209))
assert all(e <= T for e,p in stages)
edges = [e for e,p in stages]

def sums(b,c,p):
    x = np.zeros(1, dtype=np.int32)
    y = x.copy()
    for u,v in zip(b,c):
        x = np.concatenate((x-u,x,x+u))
        y = np.concatenate((y-v,y,y+v))
    return x%p, y%p

def digits(ids,d):
    out = np.empty((len(ids),d),dtype=np.int8)
    for j in range(d):
        out[:,j] = (ids%3).astype(np.int8)-1
        ids = ids//3
    return out

def join(t,P,e,p,sidecap=65000,hitcap=4096):
    h = P.shape[1]
    d = e-t+1-h
    cut = min(range(d+1),key=lambda i:max(len(P)*3**i,3**(d-i)))
    if max(len(P)*3**cut,3**(d-cut)) > sidecap:
        return None, "side"
    b = np.array([x%p for x in B[t:e+1]],dtype=np.int32)
    c = np.array([x%p for x in C[t:e+1]],dtype=np.int32)
    x,y = sums(b[h:h+cut],c[h:h+cut],p)
    need = ((-(x[:,None]+(P@b[:h])[None,:]))%p)*p \
           + (-(y[:,None]+(P@c[:h])[None,:]))%p
    need = need.ravel()
    x,y = sums(b[h+cut:],c[h+cut:],p)
    right = x*p+y
    order = np.argsort(right)
    right = right[order]
    lo = np.searchsorted(right,need)
    hi = np.searchsorted(right,need,side="right")
    count = hi-lo
    total = int(count.sum())
    if not total:
        return np.empty((0,e-t+1),dtype=np.int8), 0
    if total > hitcap:
        return None, ("hits",total)
    left = np.repeat(np.arange(len(need)),count)
    offsets = np.repeat(np.cumsum(count)-count,count)
    rcode = order[lo[left] + np.arange(total)-offsets]
    return np.column_stack((P[left%len(P)],digits(left//len(P),cut),
                            digits(rcode,d-cut))), total

def test(t):
    P = np.ones((1,1),dtype=np.int8)
    trace = []
    for e,p in stages[bisect_left(edges,t):]:
        P, result = join(t,P,e,p)
        trace.append((p,result))
        if P is None:
            return 255,trace
        if not len(P):
            return len(trace),trace
    exact = []
    for row in P.tolist():
        if sum(v*b for v,b in zip(row,B[t:])) == sum(v*c for v,c in zip(row,C[t:])) == 0:
            exact.append([(t+i,v) for i,v in enumerate(row) if v])
    if exact:
        print("EXACT EVEN SURVIVORS", t, exact, flush=True)
        return 254,trace
    return len(trace)+1,trace+[("integer",0)]

start = monotonic()
depth = bytearray(H+1)
hard = []
counts = Counter()
for t in range(11,T+1):
    d,trace = test(t)
    depth[t] = d
    counts[d] += 1
    if d >= 254:
        hard.append(t)
    if t%1000 == 0:
        print("through",t,"counts",sorted(counts.items()),flush=True)
print("first-empty depths (255=deferred):",sorted(counts.items()))
print("deferred indices:",hard)
print("depth-byte SHA256:",sha256(depth).hexdigest())
print("seconds:",round(monotonic()-start,2))
```
