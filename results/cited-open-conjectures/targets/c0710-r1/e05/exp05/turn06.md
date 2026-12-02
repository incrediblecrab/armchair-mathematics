```python
from math import gcd, isqrt, comb
from itertools import combinations
from collections import Counter
import numpy as np

# Direct determinant test on arbitrary 13-root templates, not just harvested
# templates: exhaust every possible triple anchor of reduced width <= B.
B, cap = 1536, 57
primes = (11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89)
tables = {}
invs = {}
for p in primes:
    inv = [0]+[pow(i,-1,p) for i in range(1,p)]
    invs[p] = np.array(inv,dtype=np.int32)
    sq = {i*i % p for i in range(1,p)}
    plus, minus = {}, {}
    for z in range(p):
        for sign in (False, True):
            ok = [r == 0 or ((r in sq) == sign) for r in range(p)]
            plus[z,sign] = sum(1<<j for j in range(cap+1) if ok[(z+j)%p])
            minus[z,sign] = sum(1<<(j-1) for j in range(1,cap+1) if ok[(z-j)%p])
    full = ((1<<(cap+1))-1,(1<<cap)-1)
    for s in range(2,cap+1):
        left = (1<<(cap-s))-1
        for n in range(1,s):
            pos, neg = [], []
            for r in range(p+1):
                e,w = (r,1) if r<p else (1,0)
                U = (n*w*w-s*e*e)%p
                D = (4*(s*e-n*w)*w*e*(w-e))%p
                if D == 0:
                    a,b = full
                else:
                    key = (U*U*inv[D]%p, D in sq)
                    a,b = plus[key], minus[key]
                pos.append(a)
                neg.append(b & left)
            tables[s,n,p] = (np.array(pos,dtype=np.uint64),np.array(neg,dtype=np.uint64))

if hasattr(np,"bitwise_count"):
    pop = np.bitwise_count
else:
    def pop(x):
        x = x-((x>>np.uint64(1)) & np.uint64(0x5555555555555555))
        x = (x & np.uint64(0x3333333333333333))+((x>>np.uint64(2)) & np.uint64(0x3333333333333333))
        x = (x+(x>>np.uint64(4))) & np.uint64(0x0f0f0f0f0f0f0f0f)
        return (x*np.uint64(0x0101010101010101))>>np.uint64(56)

admissible = survivors = viable_anchors = 0
images = {}
for w0 in range(2,B+1,128):
    es, ws = [], []
    for w in range(w0,min(B+1,w0+128)):
        e = np.arange(1,w,dtype=np.int32)
        e = e[np.gcd(e,w)==1]
        es.append(e)
        ws.append(np.full(e.size,w,dtype=np.int32))
    E,W = np.concatenate(es),np.concatenate(ws)
    E2,W2 = E*E,W*W
    projective = {}
    for p in primes:
        wm = W % p
        projective[p] = np.where(wm,(E%p)*invs[p][wm]%p,p).astype(np.uint8)
    for s in range(2,cap+1):
        for n in range(1,s):
            ids = np.flatnonzero((s*E > n*W) & (n*W2 > s*E2))
            admissible += ids.size
            for z,p in enumerate(primes):
                idx = projective[p][ids]
                a,b = tables[s,n,p]
                if z == 0:
                    pos,neg = a[idx],b[idx]
                else:
                    pos &= a[idx]
                    neg &= b[idx]
                if z in (4,7,10,14,19):
                    keep = pop(pos)+pop(neg) >= 13
                    ids,pos,neg = ids[keep],pos[keep],neg[keep]
                    if not ids.size:
                        break
            survivors += ids.size
            for i in ids:
                e,w = int(E[i]),int(W[i])
                U,V = n*w*w-s*e*e,s*e-n*w
                D = 4*V*w*e*(w-e)
                assert U*U+n*D == (U+2*V*e)**2 and U*U+s*D == (U+2*V*w)**2
                rs = {}
                for j in range(s-cap,cap+1):
                    y = U*U+j*D
                    if y>=0 and isqrt(y)**2 == y:
                        rs[j] = isqrt(y)
                extra = [j for j in rs if j not in (0,n,s)]
                found = False
                for more in combinations(extra,10):
                    ix = sorted((0,n,s)+more)
                    if ix[-1]-ix[0]>cap:
                        continue
                    found = True
                    roots = tuple(rs[j] for j in ix)
                    d = gcd(*roots)
                    roots = tuple(r//d for r in roots)
                    G = gcd(*(r*r-roots[0]**2 for r in roots))
                    indices = tuple((r*r-roots[0]**2)//G for r in roots)
                    images[roots] = (G,roots[0]**2,indices)
                viable_anchors += int(found)

print("B, admissible, modular survivors, viable anchors:", B,admissible,survivors,viable_anchors)
print("distinct primitive 13-root images by exact span:",sorted(Counter(v[2][-1] for v in images.values()).items()))
print("first win:",next(((r,c) for r,c in images.items() if c[2][-1]<=56),None))
print("first control:",next(((r,c) for r,c in images.items() if c[2][-1]==57),None))

# Width guarantee for a putative span-56 win with normalized offsets E.
# Each p^a || g puts E in two classes mod p^a, so at least 55 of the
# 286 triples are monochromatic (the minimum split is 6+7). Thus
# g^55 divides the product of triple gap gcds. If no tested anchor
# occurs, each gcd is <= its raw triple width divided by B+1.
# A gap belongs to at most 231 triple intervals, so AM-GM bounds
# the product of raw widths by (231*W/286)^286.
T = comb(13,3)
M = min(comb(i,3)+comb(13-i,3) for i in range(14))
L = T-M
assert (T,M,L)==(286,55,231)
def ruled_out(w):
    return (L*w)**T*56**M < (T*(B+1))**T*(w*(w+1))**M
lo,hi = 1,2
while ruled_out(hi):
    hi *= 2
while hi-lo>1:
    mid = (lo+hi)//2
    if ruled_out(mid):
        lo = mid
    else:
        hi = mid
assert ruled_out(lo) and not ruled_out(lo+1)
print("all normalized 13-root widths through:",lo,
      "necessary primitive square-difference gcd at least:",(hi*(hi+2)+55)//56)
```
