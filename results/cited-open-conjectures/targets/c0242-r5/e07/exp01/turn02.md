```python
from bisect import bisect_left
from collections import Counter, defaultdict
from itertools import product
from math import isqrt, comb
from time import monotonic
import base64, zlib
import numpy as np

packed = 'c-qxhTMon^2&~ZiA9-1;X|ipk@=)r|Uz3`FVFcW^3z7l^6)6CPN6bVOh&UrYMIcHgfzJiJVuL|(o(?cA4nAK**}p`MT4Yb5h|BMhYvt!^1tu3XV#c_h;L|fUL?0u)sHu?G5FUTztdzz~Ee}7PCRo?0%>2`NCX0vvkYBU;Jk;&LzGF#mkcRJwB=1M@KBW_NgEH`2Cs$vIIa&y+F^9KX|Iry=w+b*{+ZkKuGFt)`xP|ZCfsWe)Bpl~0|3n4(vH=j9<!?8PAF9MWJoJ%#?%x^5yZ;N#D||`'
rec = bytearray(zlib.decompress(base64.b85decode(packed)))
assert len(rec) == 4103 and rec.count(255) == 103
n, last = 8205, 4098
ends = [n-p for p in range(n,4102,-1) if all(p%q for q in range(2,isqrt(p)+1))]
B, H = [1], [0]
for k in range(1,last+1):
    B.append(-B[-1]*(n-k+1)//k)
    H.append(B[k]*k*(n-k)//(n*(n-1)))

def sums(c):
    v = np.zeros(1,np.int32)
    for x in c:
        v = np.concatenate((v-x,v,v+x))
    return v

def dig(ids,d):
    ids = ids.copy()
    v = np.empty((len(ids),d),np.int8)
    for k in range(d):
        v[:,k] = ids%3-1
        ids //= 3
    return v

def join(S,t,r):
    p = n-r
    w = S.shape[1]
    d = r-t+1-w
    a = min(range(d+1),key=lambda j:max(len(S)*3**j,3**(d-j)))
    if max(len(S)*3**a,3**(d-a)) > 1_650_000:
        return None
    c,h = (np.array([row[k]%p for k in range(r-t,-1,-1)],np.int32)
           for row in (B,H))
    m = w+a
    keys = (sums(c[m:])%p)*p + sums(h[m:])%p
    order = np.argsort(keys)
    keys = keys[order]
    x = ((-(S@c[:w])[:,None]-sums(c[w:m]))%p).ravel()
    y = ((-(S@h[:w])[:,None]-sums(h[w:m]))%p).ravel()
    targets = x*p+y
    lo = keys.searchsorted(targets)
    hi = keys.searchsorted(targets,side='right')
    cnt = hi-lo
    total = int(cnt.sum())
    if total > 160_000:
        return None
    if not total:
        return np.empty((0,r-t+1),np.int8)
    good = np.flatnonzero(cnt)
    copies = cnt[good]
    i = np.repeat(good,copies)
    j = order[lo[i]+np.arange(total)-np.repeat(np.cumsum(copies)-copies,copies)]
    A = np.column_stack((S[i//3**a],dig(i%3**a,a),dig(j,d-a)))
    assert np.all(A@c % p == 0) and np.all(A@h % p == 0)
    return A

start = monotonic()
remaining = defaultdict(list)
exact = []
peak = (0,0,0)
for t in range(15,last+1):
    if rec[t] != 255:
        continue
    j0 = bisect_left(ends,t)
    S = np.ones((1,1),np.int8)
    for j in range(j0,len(ends)):
        r = ends[j]
        A = join(S,t,r) if monotonic()-start < 220 else None
        if A is None:
            gaps = tuple(ends[i+1]-ends[i] for i in range(j,min(j+4,len(ends)-1)))
            remaining[(r,j-j0+1,gaps)].append((t,len(S),r-t+1-S.shape[1]))
            break
        peak = max(peak,(len(A),t,j-j0+1))
        if not len(A):
            rec[t] = j-j0+1
            break
        S = A
    else:
        d = last-t+1-S.shape[1]
        z0, hits = 0, []
        for s in S.tolist():
            for e in product((-1,0,1),repeat=d):
                v = s+list(e)
                if sum(x*y for x,y in zip(v,B[t:])) == 0:
                    z0 += 1
                    if sum(x*y for x,y in zip(v,H[t:])) == 0:
                        hits.append(v)
        rec[t] = 254
        exact.append((t,len(S)*3**d,z0,hits))
print("counts", sorted(Counter(rec[15:last+1]).items()), "peak (prefixes,t,join)",peak)
print("new exact tails",exact)
for key,val in remaining.items():
    print("(failed end,join,next gaps)",key,"(t,prior count,new trits)",val)
print("record_z85",base64.b85encode(zlib.compress(rec,9)).decode())
print("seconds",round(monotonic()-start,2))
```
