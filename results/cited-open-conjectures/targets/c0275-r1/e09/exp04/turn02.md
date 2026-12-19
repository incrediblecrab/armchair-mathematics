```python
from itertools import combinations
from functools import lru_cache
from math import prod
from collections import Counter
import numpy as np
from sympy import prevprime

# Certify a whole family over Q(q): keep A,...,Y at 1,2,...,128
# (successive powers of two), and leave the multiplicity of Z arbitrary.
pts = [(0,0,1),(1,0,1),(3,0,1),(0,1,1),(2,1,1),(7,1,1),
       (2,1,3),(21,3,10),(19,2,7)]
def det3(a,b,c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])
               for i in range(3))
def sign(x): return (x>0)-(x<0)
def mask(I): return sum(1<<i for i in I)
T = {I:sign(det3(*(pts[i] for i in I))) for I in combinations(range(9),3)}
assert T[6,7,8]==0
T[6,7,8]=1
@lru_cache(None)
def chi(i,j,k):
    if len({i,j,k})<3: return 0
    return (-1)**((i>j)+(i>k)+(j>k))*T[tuple(sorted((i,j,k)))]
for i,j in combinations(range(9),2):
    T[i,j,9]=next(s for h in (0,1,3) if (s:=chi(i,j,h)))
lines=[mask(I) for I in combinations(range(9),3) if not chi(*I)]
flats={mask(k for k in range(9) if not chi(i,j,k)) for i,j in combinations(range(9),2)}
beta=3-18+sum(f.bit_count()-1 for f in flats)
c=[sum((f>>i)&1 for f in flats)-1 for i in range(9)]
assert (len(lines),beta,c)==(8,13,[4]*6+[5]*3)
factors=[(511,beta)]+[(s,1) for s in lines]+[(1<<i,e) for i,e in enumerate(c)]
assert sum(e for _,e in factors)==60

C=set()
for I in combinations(range(10),4):
    v=[(-1)**j*chi(*(I[:j]+I[j+1:])) for j in range(4)]
    a=mask(i for i,s in zip(I,v) if s>0)
    b=mask(i for i,s in zip(I,v) if s<0)
    if a|b: C.update(((a,b),(b,a)))
base={}
for p in range(512):
    full=p|512
    supports=[a|b for a,b in C if not ((a & ~full)|(b & full))]
    if any(not(s&512) for s in supports): continue
    faces={0}
    for s in supports: faces |= {a|(s&511) for a in faces}
    if 511 in faces: base[p]=faces-{0}
B=sorted(base)
n=len(B)
assert (n,sum(map(len,base.values())))==(20,4956)

# With y_i=x_i^2, conjugate (t-1)^3 S by diag(prod_{p(i)=+} x_i).
# Each entry is an integer multilinear polynomial in the nine y_i.
# A coefficient at mask s contributes t^(s&255) u^(s>>8).
coeff={}
rownorm=[]
for i,p in enumerate(B):
    norm=0
    for j,r in enumerate(B):
        d=p^r
        a=[int(s in base[p] and not(s&d)) for s in range(512)]
        for k in range(9):
            b=1<<k
            for s in range(512):
                if not(s&b): a[s]-=a[s|b]
        shift=p&~r
        assert all(not(v and s&d) for s,v in enumerate(a))
        terms=[(s|shift,v) for s,v in enumerate(a) if v]
        coeff[i,j]=terms
        norm+=sum(abs(v) for _,v in terms)
    rownorm.append(norm)

# By Leibniz, the product of row sums of entry l1-norms bounds
# every determinant coefficient, even after monomial substitution.
# RHS is a product of 60 binomials.
bound=prod(rownorm)+(1<<60)
D=n*255
assert sum((s&255)*e for s,e in factors)==D
assert sum((s>>8)*e for s,e in factors)==n
primes=[]
p=65536
while prod(primes)<=bound:
    p=int(prevprime(p))
    primes.append(p)
print("bidegree bounds (t,u):",(D,n),"row norms:",rownorm,
      "coefficient bound bits:",bound.bit_length(),"primes:",primes,flush=True)

def batch_det(a,mod,inv):
    # Independent Gaussian eliminations in the last array index.
    # Reduce only pivot rows and pivot columns: unreduced entries are
    # bounded by (n+1)*mod^2, safely inside signed int64.
    det=np.ones(a.shape[2],dtype=np.int64)
    for k in range(n):
        diag=a[k,k]%mod
        bad=np.flatnonzero(diag==0)
        if bad.size and k+1<n:
            lower=(a[k+1:,k][:,bad]%mod)!=0
            idx=np.where(lower.any(axis=0),1+np.argmax(lower,axis=0),0)
            for off in np.unique(idx):
                if not off: continue
                z=bad[idx==off]
                h=k+int(off)
                v,w=a[k,k:],a[h,k:]
                v[:,z],w[:,z]=w[:,z],v[:,z]
                det[z]=-det[z]
            diag=a[k,k]%mod
        det=det*diag%mod
        if k+1<n:
            mult=(a[k+1:,k]%mod)*inv[diag]%mod
            top=a[k,k+1:]%mod
            a[k+1:,k+1:]-=mult[:,None,:]*top[None,:,:]
    return det

def mpow(a,h,p):
    z=np.ones_like(a)
    while h:
        if h&1: z=z*a%p
        a=a*a%p
        h//=2
    return z

total=0
for mod in primes:
    inv=np.zeros(mod,dtype=np.int64)
    inv[1]=1
    for k in range(2,mod):
        inv[k]=(- (mod//k)*int(inv[mod%k]))%mod
    tests=0
    for lo in range(2,D+3,256):
        ts=np.arange(lo,min(lo+256,D+3),dtype=np.int64)
        powers=np.ones((256,len(ts)),dtype=np.int64)
        for k in range(1,256): powers[k]=powers[k-1]*ts%mod
        h=np.zeros((2,n,n,len(ts)),dtype=np.int64)
        for (i,j),terms in coeff.items():
            for s,v in terms: h[s>>8,i,j]+=v*powers[s&255]
        h%=mod
        fixed=np.ones_like(ts)
        for s,e in factors:
            if s<256: fixed=fixed*mpow((powers[s]-1)%mod,e,mod)%mod
        for u in range(2,23):
            rhs=fixed.copy()
            for s,e in factors:
                if s>=256:
                    rhs=rhs*mpow((powers[s&255]*u-1)%mod,e,mod)%mod
            got=batch_det((h[0]+u*h[1])%mod,mod,inv)
            bad=np.flatnonzero(got!=rhs)
            if bad.size:
                k=bad[0]
                raise AssertionError((mod,int(ts[k]),u,int(got[k]),int(rhs[k])))
            tests+=len(ts)
    assert tests==(D+1)*(n+1)
    total+=tests
    print("prime",mod,"verified",tests,"grid determinants",flush=True)
print("All discrepancy coefficients vanish over Z:",
      prod(primes)>bound,"modulus bits:",prod(primes).bit_length(),
      "total grid determinants:",total)
print("Free variable u=t^m_Z; all positive integers m_Z and indeterminate q certified.")
```
