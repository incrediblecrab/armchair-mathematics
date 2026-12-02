```python
from itertools import product
from math import comb, factorial, gcd
from collections import Counter
from functools import lru_cache

BITS = 128
BASE = 1 << BITS
BOUND = 4**17 * factorial(24)
assert 2*BOUND < BASE

def gamma_sweep(q):
    B = []
    for e in (1,2,4):
        Q = q**e
        t = [[1]]
        for n in range(1,9):
            old = t[-1]
            t.append([1]+[old[k-1]+Q**k*old[k] for k in range(1,n)]+[1])
        B.append(t)
    L = [tuple((-1)**i*comb(d-i,i) for i in range(d//2+1)) for d in range(19)]
    def combine(rows,n,offset):
        ans = [0]*((n-offset)//2+1)
        for k in range(n):
            d = n-k
            for j,b in enumerate(L[d-offset]):
                m = b if d%2 else -b
                for i,c in enumerate(rows[k]):
                    ans[i+j] += m*c
        return tuple(ans)
    F = {(0,0,0):(1,)}
    for a,b,c in product(range(9),repeat=3):
        v = (a,b,c)
        n = a+b+c
        target = min(v)>=3 and len(set(v))==3
        if n==0 or (n>=18 and not target):
            continue
        rows = [[0]*(k//2+1) for k in range(min(n,18))]
        for i,bi in enumerate(B[0][a]):
            for j,bj in enumerate(B[1][b]):
                t = bi*bj
                for k,bk in enumerate(B[2][c]):
                    s = i+j+k
                    if s>=len(rows):
                        break
                    m = t*bk
                    for h,x in enumerate(F[i,j,k]):
                        rows[s][h] += m*x
        if n<18:
            F[v] = combine(rows,n,0)
        if target:
            for r in range(9,min(n,18)+1):
                yield v,r,combine(rows,r,1)

def unpack(x):
    p = []
    while x:
        a = x & (BASE-1)
        if 2*a >= BASE:
            a -= BASE
        p.append(a)
        x = (x-a) >> BITS
    assert p[-1]>0 and sum(map(abs,p))<=BOUND
    return tuple(p)

@lru_cache(None)
def edge_samples(p):
    d = len(p)-1
    for resolution in (8,32,128):
        groups = []
        prev = None
        for e in range(-24,25):
            for h in range(resolution,2*resolution):
                n,b = h << max(0,e), resolution << max(0,-e)
                k = gcd(n,b)
                n,b = n//k,b//k
                val = sum(c*(-n)**i*b**(d-i) for i,c in enumerate(p))
                if val:
                    sign = val>0
                    if prev != sign:
                        groups.append([])
                        prev = sign
                    groups[-1].append((n,b))
        if len(groups)==d+1 and p[0]>0:
            break
    else:
        raise ArithmeticError(("edge grid failed",p))
    for j,g in enumerate(groups):
        k = (max(0,len(g)-1-resolution) if j==0 else
             min(len(g)-1,resolution) if j==d else len(g)//2)
        groups[j] = tuple(g[i] for i in sorted(range(len(g)),key=lambda i: abs(i-k)))
    return groups

def choices(P):
    deg = [len(f)-1 for f in P]
    d = len(deg)-1
    slopes = [a-b for a,b in zip(deg,deg[1:])]
    assert slopes==sorted(slopes)
    out = [[] for _ in range(d+1)]
    a = 0
    while a<d:
        b = a+1
        while b<d and slopes[b]==slopes[a]:
            b+=1
        p = tuple(P[j][-1] for j in range(a,b+1))
        for i,g in enumerate(edge_samples(p),a):
            if 0<i<d:
                out[i].extend((slopes[a],n,t) for n,t in g)
        a=b
    return out

def signed_curve(P,j,s,n,b):
    # sign-adjusted, denominator-cleared G(-n*q^s/b; q)
    d = len(P)-1
    off = -min(0,s*d)
    p = [0]*max(off+s*i+len(f) for i,f in enumerate(P))
    for i,f in enumerate(P):
        m = (-1)**j*(-n)**i*b**(d-i)
        k = off+s*i
        for h,c in enumerate(f):
            p[k+h] += m*c
    while p and not p[-1]:
        p.pop()
    assert p and p[-1]>0
    return p

def horner_positive(p,Q):
    # If all prefixes at Q are positive, induction gives positivity
    # of each prefix on the whole half-line [Q,infinity).
    v = 0
    for x in reversed(p):
        v = v*Q+x
        if v<=0:
            return False
    return True

hist = Counter()
misses = []
for a,r,g in gamma_sweep(BASE):
    P = tuple(map(unpack,g))
    candidates = choices(P)
    d = len(g)-1
    assigned = {}
    cutoff = None
    for Q in (8,16,32,64,128,256,512):
        if not (horner_positive(P[0],Q) and horner_positive(P[-1],Q)):
            continue
        for j in range(1,d):
            if j in assigned:
                continue
            # At a hull vertex either neighboring scale is available.
            # Interleave these options so an unbounded interval is not
            # exhausted before trying the other scale.
            cs = candidates[j]
            split = next((h for h,c in enumerate(cs) if c[0]!=cs[0][0]),len(cs))
            groups = (cs[:split],cs[split:])
            order = (v[h] for h in range(max(map(len,groups))) for v in groups if h<len(v))
            for s,n,b in order:
                if horner_positive(signed_curve(P,j,s,n,b),Q):
                    assigned[j] = (s,n,b)
                    break
        if len(assigned)==d-1:
            cutoff=Q
            # Explicitly check separator ordering at Q. Their exponents
            # are nondecreasing, so this also proves order for q>=Q.
            old_s = -10**6
            N,D = 0,1
            for j in range(1,d):
                s,n,b = assigned[j]
                assert s>=old_s
                u,v = n*Q**max(0,s), b*Q**max(0,-s)
                assert N*v<u*D,(a,r,Q,j,assigned)
                old_s,N,D = s,u,v
            break
    hist[cutoff]+=1
    if cutoff is None:
        misses.append((a,r,sorted(set(range(1,d))-assigned.keys())))
    if (a,r) in (((3,4,5),9),((6,7,8),18),((8,7,6),18)):
        print("checkpoint",a,r,"valid for q >=",cutoff,
              "(-t*q^s) separators as (s,num,den)",sorted(assigned.items()),flush=True)
print("half-line certificates by cutoff",dict(hist),"unresolved",misses[:20],flush=True)
```
