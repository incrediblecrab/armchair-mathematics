```python
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from fractions import Fraction
from math import comb, sqrt
from time import monotonic
import numpy as np

start = monotonic()

@cache
def gb(n,k):
    if not 0 <= k <= n: return 0
    if k == 0 or k == n: return 1
    return gb(n-1,k-1) + (gb(n-1,k) << k)

@cache
def canonical(B):
    if not B: return ()
    m = len(B)
    best = None
    for C in permutations(B):
        cols = sorted(sum(((u >> i) & 1) << j for j,u in enumerate(C))
                      for i in range(max(C).bit_length()))
        cols = [c for c in cols if c]
        rep = tuple(sum(1 << i for i,c in enumerate(cols) if c & (1 << j))
                    for j in range(m))
        if best is None or rep < best: best = rep
    return best

def arrangements(d,m):
    out = set()
    for cols in combinations_with_replacement(range(1,1<<m),d):
        B = tuple(sum(1<<i for i,c in enumerate(cols) if c & (1<<j)) for j in range(m))
        if min(u.bit_count() for u in B) >= 3 and len(set(B)) == m:
            out.add(canonical(B))
    return sorted(out)

@cache
def core(d):
    spaces, dims = [], []
    for a in range(d+1):
        for piv in combinations(range(d),a):
            rows = []
            for p in piv:
                free = [i for i in range(p) if i not in piv]
                rows.append([2**p + sum(1<<i for i in S)
                             for j in range(len(free)+1) for S in combinations(free,j)])
            for basis in product(*rows):
                words = [0]
                for b in basis: words += [v^b for v in words]
                spaces.append(sum(1<<v for v in words))
                dims.append(a)
    assert len(spaces) == sum(gb(d,a) for a in range(d+1))
    return spaces,np.array(dims,dtype=np.int8)

@cache
def distances(d,u):
    points = sum(1<<v for v in range(1<<d) if v & u == v)
    return np.fromiter((u.bit_count()+1-(A & points).bit_count().bit_length()
                        for A in core(d)[0]),dtype=np.int8)

@cache
def data(B):
    m=len(B)
    full=(1<<m)-1
    unions=[0]*(full+1)
    types=[()]*(full+1)
    for S in range(1,full+1):
        unions[S]=unions[S & (S-1)] | B[(S & -S).bit_length()-1]
        types[S]=canonical(tuple(u for j,u in enumerate(B) if S & (1<<j)))
    d=unions[-1].bit_length()
    assert unions[-1]==(1<<d)-1
    dims=core(d)[1]
    J=np.zeros(len(dims),dtype=np.int8)
    for j,u in enumerate(B):
        J += (distances(d,u)==0).astype(np.int8) << j
    flat=np.ones(len(dims),dtype=bool)
    for S in range(1,full+1):
        flat &= ((J & S)!=0) | (distances(d,unions[S])>S.bit_count())
    ct=np.bincount((dims[flat].astype(np.int32)<<m)+J[flat],minlength=(d+1)*(1<<m))
    hist=Counter()
    for a in range(d+1):
        for S in range(full+1):
            if ct[(a<<m)+S]:
                hist[a,types[S]] += int(ct[(a<<m)+S])
    assert hist[0,()]==1 and hist[d,B]==1
    return d,tuple((a,C,c) for (a,C),c in hist.items())

@cache
def geom(h):
    return tuple((-1)**i * comb(h-i,i) for i in range(h//2+1))

@lru_cache(maxsize=24000)
def mul(p,h):
    v=[0]*(len(p)+h//2)
    for j,b in enumerate(geom(h)):
        for i,c in enumerate(p): v[i+j]+=b*c
    return tuple(v)

def add(v,p,c):
    for i,b in enumerate(p): v[i]+=c*b

@cache
def F(B,w):
    if not w:
        assert not B
        return (1,)
    d,hist=data(B)
    s=w-len(B)
    v=[0]*(1+s//2)
    for a,C,c in hist:
        for j in range(min(w-d,w-1-a)+1):
            h=s-a-j+len(C)
            assert h>0
            mult=c*gb(w-d,j) << (j*(d-a))
            add(v,mul(F(C,a+j),h),(-1 if h%2==0 else 1)*mult)
    return tuple(v)

def rows(B,r):
    d,hist=data(B)
    base=r+len(B)-d
    P=[[0]*(1+(r-1)//2) for _ in range(r)]
    for a,C,c in hist:
        for j in range(r-a+len(C)):
            h=r-a-j+len(C)
            v=mul(F(C,a+j),h-1)
            g=(c if h%2 else -c) << (j*(d-a))
            for l in range(max(0,j-base),j+1):
                add(P[l],v,g*(gb(base,j-l) << (l*(base-j+l))))
    return P

def val(p,z):
    a,b=z.numerator,z.denominator
    v,powb=p[-1],b
    for c in p[-2::-1]:
        v=c*powb-a*v
        powb*=b
    return v

def passes(p,sep):
    return (p[0]>0 and p[-1]>0 and
            all(((-1)**j)*val(p,z)>0 for j,z in enumerate(sep,1)))

def proposal(P):
    # Floating roots only suggest rationals. A certificate uses integer signs only.
    v=np.array([np.roots([c/max(p) for c in p[::-1]]) for p in P])
    if np.max(np.abs(v.imag))>1.e-7: return None
    v=np.sort(-v.real,axis=1)
    lo,hi=v.max(axis=0)[:-1],v.min(axis=0)[1:]
    if not all(0<a<b for a,b in zip(lo,hi)): return None
    return [Fraction(float(sqrt(a*b))).limit_denominator(10000) for a,b in zip(lo,hi)]

allrows=defaultdict(list)
records={}
for d,m in product((5,6,7),(2,3)):
    cases=arrangements(d,m)
    for B in cases:
        for r in range(7,16):
            p=rows(B,r)
            records[B,r]=p
            allrows[r].extend(p)
    print("orbit count",d,m,len(cases),"elapsed",round(monotonic()-start,1),flush=True)

for r,P in sorted(allrows.items()):
    sep=proposal(P)
    if sep is not None and all(passes(p,sep) for p in P):
        print("GLOBAL",r,"rows",len(P),"exact separators |t|",
              ",".join(map(str,sep)),flush=True)
    else:
        missed=[]
        for (B,k),pp in records.items():
            if k!=r: continue
            z=proposal(pp)
            if z is None or not all(passes(p,z) for p in pp):
                missed.append(B)
        print("rank",r,"individual all-n certificates",len(P)//r-len(missed),
              "unresolved",missed,flush=True)
print("family/rank pairs",len(records),"total rows",sum(map(len,allrows.values())),
      "elapsed",round(monotonic()-start,1))
```
