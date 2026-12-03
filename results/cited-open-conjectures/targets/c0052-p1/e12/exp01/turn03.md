```python
from functools import cache
from math import comb
from collections import Counter
import numpy as np

# p=x-1. A state is p^a times the distinct orbit sum of y^b z^c.
S = [[(a,b,c) for a in range(6) for b in range(e,11,2)
      for c in range(e,b+1,2) if 2*a+b+c <= 10] for e in (0,1)]

@cache
def entry(h,b,c,B,C,r):
    H = h+b+c+r-B-C
    d = (B+C-b-c,b+r-B,c+r-C)
    if H < 0 or min(d) < 0 or any(v%2 for v in d):
        return 0
    diag, off = [], []
    for v,k in zip((H,B,C),d):
        k //= 2
        diag.append(comb(v+k,k))
        off.append(comb(v+k-1,k-1) if k else 0)
    x,y,z = diag
    i,j,k = off
    return x*y*z-x*j*k-y*i*k-z*i*j-2*i*j*k

@cache
def M(r,e):
    out = S[e^(r%2)]
    D = np.zeros((len(S[e]),len(out)),dtype=object)
    for i,(a,b,c) in enumerate(S[e]):
        for j,(A,B,C) in enumerate(out):
            if 2*A+B+C < 2*a+b+c:
                continue
            for h in range(a+1):
                H = h+b+c+r-B-C
                if H < A:
                    continue
                v = entry(h,b,c,B,C,r)
                if b != c:
                    v += entry(h,c,b,B,C,r)
                D[i,j] += (-1)**(a-h)*comb(a,h)*comb(H,A)*v
    assert min(D.flat) >= 0
    return D

T = np.zeros((len(S[1]),3),dtype=object)
for s,v in [((0,9,1),(1,-4,2)),((0,7,3),(0,1,-2)),((0,5,5),(0,0,1))]:
    T[S[1].index(s)] = v

def tails(beta=(),size=0,F=T):
    yield beta,size,F
    for r in range(1,12-size):
        yield from tails((r,)+beta,size+r,M(r,1^((size+r)%2))@F)

# With r=r0+2n, r0>=12, the three determinant columns have degrees
# <= k=(B+C-b-c)/2, B, C respectively (or give zero). The other
# factor depending on n is binom(H,A). Thus deg <= k+B+C+A <= 15.
def stack(r0,e):
    L = [M(r0+2*n,e) for n in range(17)]
    first = []
    while len(L)>1:
        first.append(L[0])
        L = [v-u for u,v in zip(L,L[1:])]
    assert not np.any(L[0])
    return np.vstack(first)

stacks = {(r0,e):stack(r0,e) for r0 in (12,13) for e in (0,1)}
grid = [(1,4),(1,3),(1,6),(1,2),(1,8),(2,5),(1,1),(2,7),
        (3,8),(3,7),(3,4),(1,5),(2,9),(1,10),(2,3),(3,5)]

def separator(D):
    a,b,c = D[...,0],D[...,1],D[...,2]
    for p,q in grid:
        if np.all(q*q*a-p*q*b+p*p*c <= 0):
            return p,q
    return None

def pairfail(D):
    rows = [(j,*map(int,v)) for j,v in enumerate(D) if any(v)]
    for i,(j,a,b,c) in enumerate(rows):
        if c<0 or (not c and b<0) or (not c and not b and a>0):
            return ("orientation/constant",j,a,b,c)
        d = b*b-4*a*c
        if d<0:
            return ("self",j,a,b,c,d)
        for k,u,v,w in rows[:i]:
            g = v*v-4*u*w
            K = 2*b*v-4*(a*w+c*u)
            if K<0 and K*K>4*d*g:
                return ("pair",j,k,(a,b,c),(u,v,w),d,K,g)
    return None

small = {9:[],11:[]}
finite, infinite, degrees, witnesses = Counter(), Counter(), Counter(), {}
miss, leadmiss = [], []
for beta,size,F in tails():
    if size in small:
        a,b,c = F[S[0].index((0,0,0))]+F[S[0].index((1,0,0))]
        assert min(a,b,c)>0 and b*b>4*a*c
        small[size].append((b*b-4*a*c,beta,(a,b,c)))
    for r in range(12-size,12):
        e = 1^((size+r)%2)
        D = M(r,e)@F
        s = separator(D)
        finite[s] += 1
        if s is None and len(miss)<20:
            miss.append(("finite",beta,r,pairfail(D)))
        for a,b,c in D:
            kind = "zero" if not (a or b or c) else "quadratic+" if c>0 else "other"
            degrees["finite "+kind] += 1
    for r0 in (12,13):
        e = 1^((size+r0)%2)
        D = (stacks[r0,e]@F).reshape(16,len(S[e]),3)
        s = separator(D)
        infinite[s] += 1
        if s is not None:
            witnesses.setdefault(s,(beta,r0))
        elif len(miss)<20:
            miss.append(("infinite",beta,r0,pairfail(D[0])))
        nz = np.any(D!=0,axis=(0,2))
        good = np.all(D[:,:,2]>=0,axis=0) & (D[0,:,2]>0)
        degrees["infinite identically zero"] += int(np.sum(~nz))
        degrees["infinite quadratic+ for all n"] += int(np.sum(good))
        degrees["infinite unresolved degree"] += int(np.sum(nz & ~good))
        if np.any(nz & ~good) and len(leadmiss)<5:
            j = np.flatnonzero(nz & ~good)[0]
            leadmiss.append((beta,r0,S[e][j],D[:,j,2].tolist()))

print("small N: (count, minimum gamma-discriminant and witness)",
      {n:(len(v),min(v)) for n,v in small.items()})
print("r<12 first certified separator -p/q:",finite)
print("r>=12 first certified separator -p/q, all n by Newton differences:",infinite)
print("examples (beta,r0):",witnesses)
print("degree checks:",degrees)
print("separator exceptions:",miss,"leading exceptions:",leadmiss)
```
