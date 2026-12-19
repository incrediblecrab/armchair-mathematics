```python
from bisect import bisect_left
from collections import Counter
from hashlib import sha256
from time import monotonic
import numpy as np
from sympy import primerange

N, H, LAST = 8201, 4100, 4098
B = [1]
for k in range(H):
    B.append(-B[-1]*(N-k)//(k+1))
C = [b*(N-2*k)**2 for k,b in enumerate(B)]
stages = [(N-p,p) for p in reversed(list(primerange(H+1,N-10)))]
stages.append((LAST,8209))
edges = [e for e,p in stages]
SIDE, HITS = 1_650_000, 160_000

def residues(b,c,p):
    x = np.zeros(1,dtype=np.int32)
    y = x.copy()
    for u,v in zip(b,c):
        x = np.concatenate((x-u,x,x+u))
        y = np.concatenate((y-v,y,y+v))
    return x%p,y%p

def decode(ids,d):
    a = np.empty((len(ids),d),dtype=np.int8)
    for j in range(d):
        a[:,j] = (ids%3).astype(np.int8)-1
        ids = ids//3
    return a

def solve(t):
    P = np.ones((1,1),dtype=np.int8)
    trace = []
    for e,p in stages[bisect_left(edges,t):]:
        m,h = P.shape
        d = e-t+1-h
        cut = min(range(d+1),key=lambda j:max(m*3**j,3**(d-j)))
        L,R = m*3**cut,3**(d-cut)
        if max(L,R)>SIDE:
            return 255,trace+[(p,"side",m,d,L,R)]
        b = np.array([v%p for v in B[t:e+1]],dtype=np.int32)
        c = np.array([v%p for v in C[t:e+1]],dtype=np.int32)
        x,y = residues(b[h:h+cut],c[h:h+cut],p)
        need = ((-(x[:,None]+(P@b[:h])[None,:])%p)*p
                + (-(y[:,None]+(P@c[:h])[None,:])%p)).ravel()
        x,y = residues(b[h+cut:],c[h+cut:],p)
        right = x*p+y
        order = np.argsort(right)
        right = right[order]
        lo = np.searchsorted(right,need)
        counts = np.searchsorted(right,need,side="right")-lo
        total = int(counts.sum())
        trace.append((p,total))
        if total == 0:
            return len(trace),trace
        if total > HITS:
            return 255,trace
        left = np.repeat(np.arange(L),counts)
        offsets = np.repeat(np.cumsum(counts)-counts,counts)
        rightids = order[lo[left]+np.arange(total)-offsets]
        P = np.column_stack((P[left%m],decode(left//m,cut),decode(rightids,d-cut)))
        assert np.all((P@b)%p==0) and np.all((P@c)%p==0)
    for row in P.tolist():
        m0 = sum(v*b for v,b in zip(row,B[t:]))
        m2 = sum(v*c for v,c in zip(row,C[t:]))
        if m0 == m2 == 0:
            print("EXACT EVEN VECTOR:",[(t+j,v) for j,v in enumerate(row) if v],flush=True)
            return 254,trace
    return len(trace)+1,trace+[("integer",0)]

start = monotonic()
depth = bytearray(H+1)
hard = {}
for t in range(11,LAST+1):
    level,path = solve(t)
    depth[t] = level
    if level >= 254:
        hard[t] = path
    if t%1000 == 0:
        print("through",t,"deferred",len(hard),"seconds",round(monotonic()-start,1),flush=True)
print("depth histogram:",sorted(Counter(depth[11:LAST+1]).items()))
print("SHA256, one depth byte per index 0..4100:",sha256(depth).hexdigest())
print("deferred traces (prime, count or unmet side sizes):")
for t,path in hard.items():
    print(t,path)
print("seconds:",round(monotonic()-start,2))
```
