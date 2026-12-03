```python
import itertools, math
from collections import Counter
import numpy as np

# h(x) is the bit representing the output sign 1-2h(x).
# The first k-m inputs have mean 0, the remaining m have mean 1/2.
scale = 128
rows = [{}, {}]
raw = Counter()
for k in range(5):
    N = 1 << k
    X = np.arange(N)
    H = ((np.arange(1 << N)[:, None] >> X) & 1)
    F = 1 - 2*H
    wal = np.array([[(-1)**((x&s).bit_count()) for s in range(N)] for x in range(N)])
    nonzero = F @ wal != 0
    for m in range(k+1):
        u = k-m
        w = np.array([2**u * 3**(m-(x>>u).bit_count()) for x in range(N)])
        mass = H @ w
        cols = []
        for i in range(k):
            # Other-coordinate probability numerator, times +1 for x_i=true, -1 otherwise.
            cols.append([int(w[x]) // (2 if i<u else (1 if x>>i&1 else 3)) *
                         (1 if x>>i&1 else -1) for x in range(N)])
        gains = np.abs(H @ np.array(cols, dtype=int).reshape(k,N).T) * scale // (4**max(0,k-1))
        g0, g1 = gains[:,:u].sum(axis=1), gains[:,u:].sum(axis=1)
        types = [((s % (1<<u)).bit_count(), (s>>u).bit_count()) for s in range(N)]
        for o in range(2):
            matches = np.flatnonzero(4*mass == (2-o)*4**k)
            raw[o] += len(matches)
            for h in matches:
                st = {types[s] for s in np.flatnonzero(nonzero[h])}
                mx = tuple(sorted((a,b) for a,b in st if not any(
                    a<=c and b<=d and (a,b)!=(c,d) for c,d in st)))
                key = (int(g0[h]), int(g1[h]), mx)
                rows[o].setdefault(key, (k,m,int(h)))

def sgn(p,q,h):  # sign(p + q sqrt(h)), integer-only
    if not q or not h: return (p>0)-(p<0)
    if q<0: return -sgn(-p,-q,h)
    if p>=0: return 1
    v = q*q*h-p*p
    return (v>0)-(v<0)

cnt = Counter()
best = -1
hits = []
for r0,r1 in itertools.product(*rows):
    A,B,M = r0
    C,D,N = r1
    if not (B and C): continue
    cnt["irreducible"] += 1
    H = (A-D)**2+4*B*C
    T = A+D
    if sgn(T-2*scale,1,H)<=0: continue
    cnt["rho>1"] += 1
    # lambda=rho^2=(p+q sqrt(H))/K. For all faces, require
    # lambda>a,d and (lambda-a)(lambda-d)>bc.
    K = 4*scale**2
    p,q = T*T+H,2*T
    vals = []
    cost = 0.0
    for (a,b),(c,d) in itertools.product(M,N):
        x,y = p-K*a,p-K*d
        vals.extend((sgn(x,q,H), sgn(y,q,H),
                     sgn(x*y+q*q*H-K*K*b*c, q*(x+y), H)))
        cost = max(cost,(a+d+math.sqrt((a-d)**2+4*b*c))/2)
    result = min(vals)
    cnt[("comparison",result)] += 1
    ratio = ((T+math.sqrt(H))/(2*scale))**2/cost
    if ratio>best:
        best, arg = ratio,(r0,r1,rows[0][r0],rows[1][r1])
    if result>0 and len(hits)<8:
        hits.append((r0,r1,rows[0][r0],rows[1][r1]))
print("raw stationary outputs, canonical typings:",dict(raw))
print("distinct rows:",*[len(R) for R in rows])
print("pair classification:",dict(cnt))
print("largest numerical rho^2/degree rate:",best,arg)
print("strict hits:",hits)
```
