```python
from math import comb
from itertools import permutations
from functools import lru_cache
import sympy as sp

# Check the coatom identity and test the refined-permutation basis
# independently against flag counts, both for ordinary paving and for
# its finite-field analogue.
@lru_cache(None)
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

def flags(n,r,q):
    f=[1]*(1<<(r-1))
    for s in range(1,len(f)):
        j=s.bit_length();t=s^(1<<(j-1));i=t.bit_length()
        f[s]=f[t]*gb(n-i,j-i,q)
    return f

def gamma(f):
    r=len(f).bit_length();N=len(f);b=f.copy()
    for j in range(r-1):
        m=1<<j
        for s in range(N):
            if s&m:b[s]-=b[s-m]
    return [sum(b[N-1-t] for t in range(N//2) if not t&(t>>1) and t.bit_count()==k)
            for k in range((r-1)//2+1)]

@lru_cache(None)
def basis(n,q):
    if n==1:return ((1,),),((1,),)
    a,b=basis(n-1,q);A=[];B=[];d=n//2
    for k in range(n):
        base=[q**(n-1-k)*sum(row[i] for row in a[k:]) if i<len(a[0]) else 0 for i in range(d+1)]
        ext=[q**(n-1-k)*sum(row[i-1] for row in b[:k]) if 0<i<=len(b[0]) else 0 for i in range(d+1)]
        B.append(tuple(base));A.append(tuple(s+t for s,t in zip(base,ext)))
    return tuple(A),tuple(B)

nchecks=0
for r in range(3,13):
    m=r-1
    for n in [r,r+1,r+5]:
        for h in range(m,n):
            for q in [1,2,7]:
                den=gb(h,m,q);v=gb(n,m,q)
                f=[den*z for z in flags(n,m,q)]+[v*z for z in flags(h,m,q)]
                gs=gamma(f)
                cs=[v*gb(h-1-k,m-1-k,q)-den*gb(n-1-k,m-1-k,q) for k in range(m)]
                assert min(cs)>0
                A,_=basis(m,q)
                assert [sum(c*row[i] for c,row in zip(cs,A)) for i in range(len(gs))]==gs
                nchecks+=1
print("Coatom/permutation identities verified:",nchecks)

# Check common interlacing, not just individual real-rootedness.
# A common system of strict rational separators certifies that every
# nonnegative combination has all real roots.
from fractions import Fraction
import numpy as np
def check(n,q):
    A,_=basis(n,q);d=n//2
    lo=[-float('inf')]*(d-1);hi=[0.]*(d-1)
    for row in A:
        roots=np.roots([c/max(row) for c in row[::-1]])
        if np.max(abs(roots.imag),initial=0)>1e-8:return "individual?"
        roots=sorted(roots.real,reverse=True)+[-float("inf")]*(d-len(roots))
        for i in range(d-1):
            lo[i]=max(lo[i],roots[i+1]);hi[i]=min(hi[i],roots[i])
    for j,(a,b) in enumerate(zip(lo,hi),1):
        if not a<b:return "no common gap?"
        z=Fraction.from_float((a+b)/2 if np.isfinite(a) else 2*b)
        if not all((-1)**j*sum(c*z**i for i,c in enumerate(row))>0 for row in A):return "uncertified"
    return "yes"
for q in [1,2,7,257,65537]:
    print(q,[(n,check(n,q)) for n in [4,5,6,7,10,15,20,25,30]])
```

