```python
from functools import cache
from math import prod
from fractions import Fraction
from sympy import primerange

@cache
def G(q,n,j):
    if not 0 <= j <= n:
        return 0
    j = min(j,n-j)
    return prod(q**(n-i)-1 for i in range(j)) // prod(q**(i+1)-1 for i in range(j))

@cache
def transform(r):
    full = (1 << (r-1))-1
    stable = [s for s in range(1 << (r-2)) if not (s & (s << 1))]
    rows = []
    for t in range(full+1):
        ranks = [j for j in range(1,r) if t & (1 << (j-1))]
        w = [0]*((r-1)//2+1)
        for s in stable:
            if not (s & t):
                w[s.bit_count()] += (-1)**((full ^ s ^ t).bit_count())
        rows.append((ranks,w))
    return rows

@cache
def weights(q,n,r):
    W = [[0]*r for _ in range((r-1)//2+1)]
    for ranks,w in transform(r):
        first = ranks[0] if ranks else 0
        ext = prod(G(q,n-i,j-i) for i,j in zip(ranks,ranks[1:]))
        for row,v in zip(W,w):
            row[first] += v*ext
    return W

def gamma(q,n,r,N):
    return tuple(sum(u*v for u,v in zip(row,N)) for row in weights(q,n,r))

def deleted(q,n,r,k):
    return gamma(q,n,r,[1]+[G(q,n,j)-G(q,k,j) for j in range(1,r)])

def pencil(q,r,m):
    return gamma(q,r,r,[1]+[G(q,r,j)-G(q,r-2,j)-(q+1-m)*(G(q,r-1,j)-G(q,r-2,j))
                              for j in range(1,r)])

def disc(g):
    if len(g)==3:
        a,b,c=g
        return b*b-4*a*c
    a,b,c,d=g
    return b*b*c*c-4*a*c**3-4*d*b**3-27*d*d*a*a+18*a*b*c*d

def check(label,g):
    D = disc(g)
    if min(g)<=0 or D<=0:
        print("EXCEPTION",label,g,D,flush=True)
        if D<0:
            raise SystemExit
    return D

Q = set()
for p in primerange(2,65):
    v=int(p)
    while v<=64:
        Q.add(v)
        v*=int(p)
Q=sorted(Q | {81,97,125,128,169,251,256,257,1024,65537})
grid = [Fraction(i,128) for i in range(1,257)] + [Fraction(i,8) for i in range(17,81)] + [Fraction(16),Fraction(32)]
def brackets(q,g):
    signs = [sum(a*(-q*u.numerator)**i*u.denominator**(len(g)-1-i)
                 for i,a in enumerate(g)) for u in grid]
    out=[]
    prev,sgn=Fraction(0),1
    for u,v in zip(grid,signs):
        if not v: continue
        if (v>0)!=(sgn>0): out.append((prev,u))
        prev,sgn=u,v
    return out

for r in (6,7):
    counts=[0,0]
    for q in Q:
        samples=[]
        for n in range(r,25):
            for k in range(n):
                g=deleted(q,n,r,k)
                check(('flat',q,n,r,k),g)
                counts[0]+=1
                if n in (r,r+1,r+5,24) and k in (0,n//2,n-1):
                    samples.append(g)
        ms=range(2,q+2) if q<=1024 else (2,3,4,q//4,q//2,q,q+1)
        for m in ms:
            g=pencil(q,r,m)
            check(('pencil',q,r,m),g)
            counts[1]+=1
            if m in (2,q//2,q+1): samples.append(g)
        if q in (2,3,4,8,64,257,65537):
            B=[brackets(q,g) for g in samples]
            if all(len(b)==(r-1)//2 for b in B):
                print("r,q",r,q,"enclosures for successive positive roots of Gamma(-q*t), sampled extrema:",
                      [(str(min(b[i][0] for b in B)),str(max(b[i][1] for b in B))) for i in range((r-1)//2)])
            else: print("grid misses",r,q,[b for b in B if len(b)!=(r-1)//2][:1])
    print("r",r,"field orders",len(Q),"tested (flat,pencil)",counts)
    for label,g in [(('pencil',2,r,2),pencil(2,r,2)),(('flat',2,r+1,r,r-1),deleted(2,r+1,r,r-1))]:
        print("example",label,"gamma",g,"discriminant",disc(g))
```
