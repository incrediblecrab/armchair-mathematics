```python
from fractions import Fraction
from functools import lru_cache
from math import comb, lcm
from random import Random
from time import monotonic
import numpy as np

# Test a combinatorial explanation for the negative interaction integer:
# -C should count the strict partitions in [mu, lambda[2:]], with zero
# for an empty interval. Then, with the other parts fixed, decreasing
# mu[0] can only decrease the ACTUAL slope, for every pair of arm lengths.
def between(lo,hi):
    if len(lo)>len(hi) or any(a>b for a,b in zip(lo,hi)):
        return 0
    if not hi:
        return 1
    w=[1]*(hi[0]+2)
    for i in reversed(range(len(hi))):
        low=lo[i] if i<len(lo) else 0
        z=int(low==0)*w[0]
        v=[z]*len(w)
        for prev in range(1,len(w)):
            a=prev-1
            if max(1,low)<=a<=hi[i]:
                z+=w[a]
            v[prev]=z
        w=v
    return w[-1]

def triangular(L,M):
    r,k=len(L),len(M)
    g=[0]*r
    for i in range(r-2,-1,-1):
        m=M[i] if i<k else 1
        g[i+1]=(0 if i<k else (-1)**(i-k))-sum(
            comb(L[j]-m+j-i-1,j-i-1)*g[j]
            for j in range(i+2,r) if L[j]>=m)
    return g

def extend(L,M,e,h):
    s=L[0]+e
    return (tuple(range(s+h,s,-1))+(s,s-1)+L[2:],
            tuple(range(s+h-2,s-2,-1))+M)

@lru_cache(maxsize=256)
def direct(L,M):
    cells=[(r,j) for r,x in enumerate(L)
           for j in range(r+(M[r] if r<len(M) else 0),r+x)]
    pos={p:i for i,p in enumerate(cells)}
    I=[0]
    for i,(r,j) in enumerate(cells):
        req=sum(1<<pos[p] for p in ((r-1,j),(r,j-1)) if p in pos)
        I+=[v|(1<<i) for v in I if v&req==req]
    idx={v:i for i,v in enumerate(I)}
    edges=[]
    for i in range(len(cells)):
        bit=1<<i
        pairs=[(j,idx[v|bit]) for j,v in enumerate(I)
               if not v&bit and v|bit in idx]
        edges.append(np.asarray(pairs,dtype=np.intp).T)
    n=len(cells)
    c=[0]
    v=np.zeros(len(I),object)
    v[0]=1
    for k in range(1,n+1):
        a=v.copy()
        for src,dst in edges:
            a[dst]+=a[src]
        v=a-v
        c.append(int(v[-1]))
    assert c[1]==1 and c[2]+2==len(I) and min(c[1:])>0
    den=lcm(*range(1,n+1))
    s=Fraction(sum((-1)**(j-1)*(den//j)*c[j] for j in range(1,n+1)),den)
    if s<0:
        print("WITNESS",L,M,s,"complete c",c,flush=True)
        raise SystemExit
    return s

def delta(b,e,h):
    X,Y=b+e+h-2,b+e-2
    def beta(i,j):
        return Fraction(1,(i+j+1)*comb(i+j,i))
    return h*beta(X,Y)/(X+Y+2)+beta(X,Y+h+1)/(X+Y+h+3)

start=monotonic()
rng=Random(26111710)
n=entries=nonempty=0
for _ in range(3500):
    b=rng.randint(3,95)
    r=rng.randint(2,min(b,45))
    L=(b,b-1)+tuple(sorted(rng.sample(range(1,b-1),r-2),reverse=True))
    k=rng.randrange(r-1)
    M=[]
    for i in range(k):
        hi=min(L[i+1],M[-1]-1 if i else b-2)
        M.append(rng.randint(k-i,hi))
    M=tuple(M)
    g=triangular(L,M)
    for j in range(1,r):
        assert (-1)**(j-1+k)*g[j]==between(M[j-1:],L[j+1:])
        entries+=1
    nonempty+=bool(between(M,L[2:]))
    n+=1
print("triangular elimination vs literal strict-partition intervals:",
      n,"cores",entries,"entries",nonempty,"nonzero first interactions",flush=True)

# For an empty M the clipped core has one inner part b-1 instead.
# The same integer and the same positive delta are predicted.
checks=0
labels=set()
examples=[]
for b in range(3,9):
    for _ in range(12):
        L=(b,b-1)+tuple(i for i in range(b-2,0,-1) if rng.randrange(2))
        k=rng.randrange(max(1,len(L)-1))
        M=[]
        for i in range(k):
            hi=min(L[i+1],M[-1]-1 if i else b-2)
            M.append(rng.randint(k-i,hi))
        M=tuple(M)
        for e,h in ((2,2),(2,6),(6,2)):
            if (L,M,e,h) in labels:
                continue
            labels.add((L,M,e,h))
            T=(b-1,)+M[1:]
            full=direct(*extend(L,M,e,h))
            clip=direct(*extend(L,T,e,h))
            gap=clip-full
            N=between(M,L[2:])
            assert gap==N*delta(b,e,h),(L,M,e,h,gap,N)
            checks+=1
            if N>0 and b>=7 and e+h==8:
                examples.append((b+e+h,L,M,e,h,N,full,clip,gap))
print("independent complete-chain slope differences",checks,
      "all equal interval cardinality times positive arm factor",flush=True)
if examples:
    print("sample (width, L,M,e,h,interval count,full,clipped,difference)",
          max(examples),flush=True)
print("seconds",round(monotonic()-start,1),flush=True)
```
