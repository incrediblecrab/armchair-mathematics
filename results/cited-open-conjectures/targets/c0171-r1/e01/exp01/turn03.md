```python
from math import gcd, isqrt
from functools import cache
import numpy as np

# All lengths, including odd lengths as a relaxation. For thin interfaces
# also relax the singleton-end and singleton-middle requirements.
W, S = 24, 1 << 36
D, INF = 3*W, 1 << 60
N = W*W*D
ks = {a: range(0, a, 1 if a % 2 == 0 else 2) for a in range(1, W+1)}

def ix(a, t, d):
    return ((a-1)*W + t-1)*D + d-1

@cache
def etable(m):
    p = (m*S)**2
    return np.array([[isqrt(p//(e*d)) for d in range(1, D+1)]
                     for e in range(1, D+1)], dtype=np.int64)

# E[a-1,t-1,e-1,d-1] pays for the incoming interface of bag a.
E = np.empty((W,W,D,D), dtype=np.int64)
for a in range(1,W+1):
    for t in range(1,W+1):
        E[a-1,t-1] = etable(a*t)
etable.cache_clear()

# State flags: bit 0 = widened interior; bit 1 = a thin interface.
V = np.full((4,N), INF, dtype=np.int64)
src, dst, mask, add = [], [], [], []
ends = np.full(N, INF, dtype=np.int64)
for a in range(1,W+1):
    for b in range(1,W+1):
        g = gcd(a,b)
        for q in range(1,g+1):
            s, u = b*q//g, a*q//g
            h = 2*int(q<g)
            for k in ks[a]:
                d = k+s
                y = ix(b,u,d)
                V[h,y] = min(V[h,y], S*a*k//(2*d)-S//2)
                for t in range(1,W+1):
                    d = k+s+t
                    src.append(ix(a,t,d))
                    dst.append(ix(b,u,d))
                    mask.append(h | int(a>1))
                    add.append(S*a*k//(2*d)-S//2)
    for t in range(1,W+1):
        for k in ks[a]:
            d = t+k
            ends[ix(a,t,d)] = S*a*k//(2*d)-S//2
X,Y,F,C = [np.array(x, dtype=np.int64) for x in (src,dst,mask,add)]
del src,dst,mask,add
dest = [(f|F)*N+Y for f in range(4)]

def pay(f):
    v = V[f].reshape(W,W,D,1)
    return (v+E).min(axis=2).ravel()

print("width cutoff", W, "transitions after eliminating previous degree", len(X), flush=True)
for it in range(1,81):
    nxt = V.copy()
    for f in range(4):
        base = pay(f)[X]
        np.minimum.at(nxt.ravel(), dest[f], np.where(base<INF, base+C, INF))
    if np.array_equal(nxt,V):
        print("Bellman fixed point after", it, "rounds; reachable states",
              np.count_nonzero(V<INF), flush=True)
        for f, name in [(1,"complete"), (3,"at least one thin interface")]:
            p = pay(f)
            valid = (p<INF) & (ends<INF)
            z = int((p[valid]+ends[valid]).min())
            print(name, ": all-length certified lower bound on R - (#bags)/2 =",
                  z, "/", S, "approximately", z/S, flush=True)
        break
    V = nxt
    if it % 10 == 0:
        print("round", it, flush=True)
else:
    print("No fixed point: no all-length claim.")
```
