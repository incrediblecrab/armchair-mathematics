```python
import tempfile
from pathlib import Path
work = Path(tempfile.mkdtemp(prefix="ap70_", dir="."))
src = r'''
from itertools import combinations
from functools import lru_cache
from math import gcd, prod, isqrt

def primes(n):
    n = abs(n)
    out = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0: n //= p
        p = 3 if p == 2 else p+2
    if n > 1: out.append(n)
    return tuple(out)

def insert(b, x):
    while x:
        k = x.bit_length()-1
        if k not in b:
            b[k] = x
            return True
        x ^= b[k]
    return False

def shape(I):
    s = min(I)
    g = gcd(*(i-s for i in I))
    return tuple(sorted((i-s)//g for i in I))

def model(H):
    _,u,v,w = H
    return (-v*w, -u*w, -u*v)

def local(e,p):
    bits = 3 if p == 2 else 2
    @lru_cache(None)
    def sc(n):
        assert n
        k = 0
        while n%p == 0:
            k ^= 1
            n //= p
        if p == 2: return (k<<2) | ((n%8)//2)
        return (k<<1) | int(pow(n%p,(p-1)//2,p) != 1)
    L = {}
    def add(a):
        s,t,u = map(sc,a)
        if s^t^u == 0: insert(L,s | (t<<bits))
    for j in range(3):
        a = [e[j]-z for z in e]
        a[j] = prod(v for v in a if v)
        add(a)
    # E(Q_p)/2E(Q_p) has dimension 2 at odd p and 3 at 2.
    # Only use a local condition once the entire image has been generated.
    if p == 2 and len(L)<bits:
        for n in range(1,32,2): add([n-4*z for z in e])
    v = 1
    while v <= 8*p*p*(e[-1]-e[0]) and len(L)<bits:
        for r in e:
            for m in (range(1,32,2) if p==2 else range(1,p)):
                a = [r+v*m-z for z in e]
                if all(a): add(a)
                if len(L)==bits: break
            if len(L)==bits: break
        v *= p
    if len(L) != bits: return None
    dual = {}
    for c in range(1,1<<(2*bits)):
        if all((c & l).bit_count()%2==0 for l in L.values()):
            insert(dual,c)
    return sc,bits,tuple(dual.values())

@lru_cache(None)
def rank_bound(H):
    e = model(H)
    # Kummer coordinates (x-e0,x-e1); x-e0 is nonnegative over R.
    # Outside primes dividing the corresponding root differences
    # their valuations are even, including at a denominator of x.
    P = [primes(prod(e[j]-e[k] for k in range(3) if j!=k))
         for j in (0,1)]
    gens = [(p,1) for p in P[0]] + [(1,p) for p in (-1,)+P[1]]
    rows = {}
    for p in sorted({2,*P[0],*P[1]}):
        dat = local(e,p)
        if dat is None: continue
        sc,bits,dual = dat
        loc = [sc(a) | (sc(b)<<bits) for a,b in gens]
        for c in dual:
            row = sum((((c&z).bit_count()%2)<<j) for j,z in enumerate(loc))
            insert(rows,row)
        if len(gens)-len(rows)==2: break
    upper = len(gens)-len(rows)-2
    assert upper>=0
    return upper

def masks():
    return [(0,*S,w) for w in (12,13)
            for S in combinations(range(1,w),4)]

def good5(K):
    return len({i%5 for i in K})==4

def lane_proof(H):
    return any(good5(K) and rank_bound(shape(K))==0
               for K in combinations(H,4))
'''
(work/"descent.py").write_text(src)
exec(src)
from collections import Counter
bench = [i for i in range(70) if isqrt(1+24*i)**2==1+24*i]
M = masks()
K = sorted({shape(k) for h in M for k in combinations(h,4) if good5(k)})
R = [h for h in M if not lane_proof(h)]
print("work",work,"benchmark",bench)
print("quartet shapes by certified rank upper bound",sorted(Counter(map(rank_bound,K)).items()))
print("span / normalized masks / eliminated by good reduction / unresolved")
for w in (12,13):
    total = sum(h[-1]==w for h in M)
    rem = sum(h[-1]==w for h in R)
    print(w,total,total-rem,rem)
print("unresolved placements in 14 slots",sum(14-h[-1] for h in R))
print("first unresolved masks",R[:10])
```
