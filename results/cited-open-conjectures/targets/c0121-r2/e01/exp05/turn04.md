```python
from math import comb
from fractions import Fraction
from random import Random
from collections import Counter
from functools import lru_cache

@lru_cache(maxsize=100000)
def C(n,r):
    return comb(n,r) if 0 <= r <= n else 0

def rows(abc,i,j,K):
    a,b,c = abc
    N,L,R = a+b+c,a+c,b+c
    # Pack the z coefficients in base B > 13^N, the total coefficient sum
    # of any product under test. All accumulations before unpacking are positive.
    width = max(1,(4*N+7)//8)
    bits = 8*width
    B = 1 << bits
    def pack(v):
        return int.from_bytes(b''.join(x.to_bytes(width,'little') for x in v),'little')
    def unpack(v,n):
        data = v.to_bytes(width*n,'little')
        return [int.from_bytes(data[p:p+width],'little') for p in range(0,len(data),width)]
    acc = dict.fromkeys(K,0)
    powers = {0:1}
    def H(h,l,d,e):
        # Given a prescribed h-set U with |U intersect D|=l, sum
        # (1+z)^|S intersect D| over e-subsets S containing U, |D|=d.
        if l not in powers:
            powers[l] = (1+B)**l
        return powers[l]*pack(C(d-l,r)*C(N-h-r,e-h-r)
                              for r in range(min(d-l,e-h)+1))
    for h in range(min(i,j,max(K))+1):
        keys = [k for k in K if 0<=k-h<=min(j,R)]
        if not keys: continue
        X = {}
        for u in range(max(0,h-b-c),min(a,h)+1):
            # U has u members of type 10, v of type 01, h-u-v of type 11.
            # Sum over v first: the right endpoint count h-u is fixed.
            V = 0
            for v in range(max(0,h-u-c),min(b,h-u)+1):
                l = h-v
                if l not in X: X[l] = H(h,l,L,i)
                V += C(b,v)*C(c,h-u-v)*X[l]
            V *= C(a,u)
            Y = unpack(H(h,h-u,R,j),min(j,R)+1)
            for k in keys:
                if Y[k-h]:
                    acc[k] += (V*Y[k-h]) << (bits*h)
    return {k:unpack(v,min(i,L)+min(i,j)+1) for k,v in acc.items()}

# Independent small check by multiplying the specified marker polynomials.
def literal(abc):
    F = {(0,0,0,0):1}
    for (l,r),power in zip(((1,0),(0,1),(1,1)),abc):
        p = Counter({(0,0,0,0):1})
        for x in range(l+1): p[1,0,0,x]+=1
        for y in range(r+1): p[0,1,y,0]+=1
        for x in range(l+1):
            for y in range(r+1):
                p[1,1,y,x]+=1; p[1,1,y+1,x+1]+=1
        for _ in range(power):
            G = Counter()
            for v,n in F.items():
                for w,m in p.items(): G[tuple(x+y for x,y in zip(v,w))]+=n*m
            F=G
    return F
for abc in [(1,2,2),(2,3,0),(1,0,3)]:
    N=sum(abc); F=literal(abc)
    for i in range(N+1):
        for j in range(N+1):
            for k,row in rows(abc,i,j,range(2*j+1)).items():
                assert row==[F.get((i,j,k,q),0) for q in range(len(row))]
print("Conditional-subset extraction agrees with literal multiplication.",flush=True)

rng=Random(261009312)
for N in (32,64,96,256,512):
    products=[
        (N-2,1,1),(1,N-2,1),(1,1,N-2),(N//2,N-N//2,0),
        (N//3,N//3,N-2*(N//3)),(N//8,5*N//8,N-6*N//8)]
    stats=Counter()
    best=(0,0,None)
    for abc in products:
        a,b,c=abc
        pairs={(3,7*N//8),(N-3,5),(8,N-2),(N//2,8)}
        if N<=96:
            pairs.update([(N//2,N//2),(N-2,N-1),(N//4,3*N//4),
                          (7*N//8,N//2),(N-1,N),(N,N-1)])
        elif N==256 and min(abc)<=1:
            pairs.add((N//3,2*N//3))
        for i,j in sorted(pairs):
            kmax=min(b+c,j)+min(i,j)
            K=(range(kmax+1) if N<=64 or kmax<=30 else
               sorted({0,1,2,3,kmax,kmax-1,kmax-2,kmax//4,kmax//2,3*kmax//4}
                      | {rng.randrange(kmax+1) for _ in range(12)}))
            for k,row in rows(abc,i,j,K).items():
                support=[p for p,v in enumerate(row) if v]
                if not support: continue
                stats['rows']+=1
                lo,hi=support[0],support[-1]
                if hi-lo+1!=len(support):
                    print("GAP",abc,(i,j,k),lo,row[lo:hi+1],flush=True)
                    raise SystemExit
                stats['triples']+=max(0,hi-lo-1)
                for q in range(lo+1,hi):
                    n,d=row[q]**2,row[q-1]*row[q+1]
                    if n<d:
                        print("NEGATIVE",abc,(i,j,k),q,row[q-1:q+2],flush=True)
                        raise SystemExit
                    if not best[1] or n*best[1]<best[0]*d:
                        best=n,d,(abc,(i,j,k),q)
    n,d,arg=best
    # Short exact rational bracket rather than printing thousand-digit ratios.
    milli=(1000*n)//d
    print("N",N,dict(stats),"smallest tested ratio in",
          (str(Fraction(milli,1000)),str(Fraction(milli+1,1000))),
          "at",arg,flush=True)
```
