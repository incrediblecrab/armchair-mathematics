```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd, isqrt
from time import monotonic
import base64, zlib
import numpy as np

start = monotonic()
def sq(n):
    return n >= 0 and isqrt(n)**2 == n

@lru_cache(maxsize=180000)
def norm(w):
    g = gcd(*w)
    w = tuple(x//g for x in w)
    return min(w, tuple(w[-1]-x for x in reversed(w)))

def shape(v):
    return norm(tuple(x-v[0] for x in v))

windows = {}
best = 0
def store(a, q, v):
    global best
    assert a > 0 and q != 0 and all(sq(a+i*q) for i in v)
    if len(v) > best:
        best = len(v)
        if best >= 13:
            hits = [(i, isqrt(a+i*q)) for i in range(57) if sq(a+i*q)]
            print("WIN", a, q, hits, flush=True)
    # The conic can have a zero at an anchor. It counts for the score,
    # but do not use it as a positive-square witness for a submask.
    v = tuple(i for i in v if a+i*q > 0)
    if len(v) < 5:
        return
    old = windows.get(v)
    if old is None or max(a, abs(q)) < max(old[0], abs(old[1])):
        windows[v] = a, q

for q in range(1,1801):
    groups = defaultdict(list)
    for r in range(1,q+1):
        if gcd(r,q) == 1:
            groups[r*r%q].append(r)
    for rs in groups.values():
        roots = [r+k*q for k in range(8) for r in rs]
        j = 0
        for i,r in enumerate(roots):
            j = max(j,i+1)
            while j < len(roots) and roots[j]**2-r*r <= 56*q:
                j += 1
            if j-i >= 5:
                store(r*r,q,tuple((s*s-r*r)//q for s in roots[i:j]))

ALL = (1<<57)-1
P = (7,11,13,17,19,23,29,31,37,41,43,47)
def conics(H, cmax, prior=0, stop=206):
    uv = np.array([(u,v) for v in range(1,H+1) for u in range(-H,H+1)
                   if max(abs(u),v)>prior and u and u!=v and gcd(u,v)==1], dtype=np.int64)
    U,V = uv.T
    ratios, tables = {}, {}
    for p in P:
        inv = np.array([0]+[pow(i,-1,p) for i in range(1,p)], dtype=np.int64)
        ratios[p] = np.where(V%p==0,p,(U%p)*inv[V%p]%p).astype(np.uint8)
        residues = {i*i%p for i in range(p)}
        tables[p] = [[sum(1<<i for i in range(57) if (a+q*i)%p in residues)
                      for q in range(p)] for a in range(p)]
    count, zero = 0, 0
    for c in range(2,cmax+1):
        for b in range(1,c):
            if monotonic()-start > stop:
                print("Conic height",H,"stopped before anchors",b,c,
                      "checked slopes",count,"with a zero anchor",zero,flush=True)
                return
            mask = np.full(len(U), ALL^(1|(1<<b)|(1<<c)), dtype=np.uint64)
            for p in P:
                T = [tables[p][(b*t*t-c)**2%p][4*t*(t-1)*(c-b*t)%p] for t in range(p)]+[ALL]
                mask &= np.array(T,dtype=np.uint64)[ratios[p]]
            idx = np.flatnonzero((mask & (mask-np.uint64(1)))!=0)
            checked = set()
            for k in idx:
                u,v = int(U[k]),int(V[k])
                D = b*u*u-c*v*v
                Q = 4*u*v*(u-v)*(c*v-b*u)
                if not D or not Q:
                    continue
                A = D*D
                g = gcd(A,Q)
                key = (A//g,Q//g)
                if key in checked:
                    continue
                checked.add(key)
                count += 1
                # Check the parameterization including its zero-root cases.
                assert A+b*Q == (D+2*v*(c*v-b*u))**2
                assert A+c*Q == (D+2*u*(c*v-b*u))**2
                zero += int(not (A+b*Q and A+c*Q))
                m = int(mask[k])
                hits = [0,b,c]
                while m:
                    bit = m & -m
                    m ^= bit
                    i = bit.bit_length()-1
                    if sq(A+i*Q):
                        hits.append(i)
                if len(hits)>=5:
                    store(A,Q,tuple(sorted(hits)))
        if c in (9,18,28):
            print("Conic height",H,"through third anchor",c,"windows",len(windows),
                  "elapsed",round(monotonic()-start,1),flush=True)
    print("Completed conic height",H,"third anchor through",cmax,
          "checked slopes",count,"with a zero anchor",zero,flush=True)

conics(256,28,stop=125)
if monotonic()-start<100:
    conics(640,18,prior=256,stop=206)

wit = {}
for w,(a,q) in windows.items():
    for k in (5,6):
        for t in combinations(w,k):
            s = shape(t)
            g = gcd(*(x-t[0] for x in t))
            if tuple((x-t[0])//g for x in t)==s:
                A,Q = a+q*t[0],q*g
            else:
                A,Q = a+q*t[-1],-q*g
            assert Q and all(A+i*Q>0 and sq(A+i*Q) for i in s)
            if s not in wit or max(A,abs(Q))<max(wit[s][0],abs(wit[s][1])):
                wit[s] = A,Q
print("Primitive witnesses",Counter(map(len,wit)),"maximum window hits",best,flush=True)

masks = [(0,1,2,4,7,20,29,30,33,41,42,51,56),
         (0,2,10,13,24,25,27,31,32,38,44,53,54),
         (0,1,2,7,26,29,33,35,40,44,48,51,56)]
for v in masks:
    print("MASK",v,flush=True)
    for k in (5,6):
        short = Counter(shape(t) for t in combinations(v,k) if shape(t)[-1]<=18)
        print(k,"short distinct / placements",len(short),sum(short.values()),
              "unwitnessed",[s for s in sorted(short) if s not in wit],flush=True)

for k,L in ((5,18),(6,18)):
    table = [s for t in combinations(range(1,L+1),k-1) if (s:=(0,)+t)==shape(s)]
    bits = sum(1<<j for j,s in enumerate(table) if s in wit)
    raw = bits.to_bytes((len(table)+7)//8,"little")
    print("Positive-witness table: size, span, shapes, witnessed, zlib/base85",
          k,L,len(table),bits.bit_count(),base64.b85encode(zlib.compress(raw,9)).decode(),flush=True)
```
