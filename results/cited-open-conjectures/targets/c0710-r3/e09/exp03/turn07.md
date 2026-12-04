```python
from itertools import combinations
from functools import reduce
from fractions import Fraction
from math import gcd, isqrt
from collections import Counter
import numpy as np

U = (0,1,3,11,22,25,32,36,41,42,48,49,55)
B = (0,1,3,11,22,25,32,36)
def shape(A):
    a = min(A)
    g = reduce(gcd, (i-a for i in A))
    T = tuple(sorted((i-a)//g for i in A))
    return min(T,tuple(T[-1]-v for v in reversed(T)))
def pairings(A):
    if not A:
        yield ()
        return
    for j in range(1,len(A)):
        for t in pairings(A[1:j]+A[j+1:]):
            yield ((A[0],A[j]),)+t

# Test the entire affine-reflection / reciprocal-pair geometry, independently
# of having the historical exclusion tables. A finite center c requires
# ab-c(a+b) to be the same for all three pairs.
sym, rec = [], []
for A in combinations(U,6):
    for pairs in pairings(A):
        s = [a+b for a,b in pairs]
        v = [a*b for a,b in pairs]
        if len(set(s))==1:
            sym.append((A,pairs))
            continue
        j = next(j for j in (1,2) if s[j]!=s[0])
        c = Fraction(v[j]-v[0],s[j]-s[0])
        if len({b-c*a for a,b in zip(s,v)})==1:
            rec.append((A,pairs,str(c)))
print("six-subset reflection pairings",sym)
print("six-subset finite reciprocal pairings",rec)
L=(0,2,5,7,15,22)
R=(0,2,7,11,18,23)
for A in (L,R,L+(26,)+tuple(33+r for r in R)):
    print("known join piece",A,"matches",[T for T in combinations(U,len(A)) if shape(A)==shape(T)])

# A realized five-subset cannot be a historical two-sided impossibility cut.
# Enumerate rational secants on each triple's conic; verify every witness
# retained by exact isqrt on all 13 indices. An unwitnessed subset is NOT a cut.
kl=[(k,l) for l in range(1,201) for k in range(-200,201) if gcd(k,l)==1]
k,l=np.array(kl,dtype=np.int64).T
counts=np.array([i.bit_count() for i in range(1<<len(U))],dtype=np.uint8)
witness={}
for i,j,h in combinations(U,3):
    I,D=j-i,h-i
    xi=D*l*l-I*k*k
    q=4*k*l*(I*k-D*l)*(l-k)
    a=xi*xi-i*q
    mask=np.zeros(len(q),dtype=np.uint16)
    for n,z in enumerate(U):
        v=a+z*q
        r=np.sqrt(np.maximum(v,0)).astype(np.int64)
        # Exact integer correction and certification, including zero.
        r-=(r*r>np.maximum(v,0))
        r+=((r+1)*(r+1)<=np.maximum(v,0))
        assert np.all((r*r<=np.maximum(v,0)) & ((r+1)*(r+1)>np.maximum(v,0)))
        mask|=(r*r==v).astype(np.uint16)<<n
    for sign in (-1,1):
        ids=np.flatnonzero((sign*q>0)&(counts[mask]>=5))
        masks,idx=np.unique(mask[ids],return_index=True)
        for m,t in zip(masks,ids[idx]):
            A,Q=int(a[t]),int(q[t])
            hits=tuple(z for z in U if A+z*Q>=0 and isqrt(A+z*Q)**2==A+z*Q)
            assert int(m)==sum(1<<U.index(z) for z in hits)
            for F in combinations(hits,5):
                if (F,sign) not in witness or abs(Q)<abs(witness[F,sign][1]):
                    witness[F,sign]=(A,Q)
all5=list(combinations(U,5))
def status(F):
    return sum(int((F,s) in witness) for s in (-1,1))
print("five-subset witness counts by number of realized orientations (0=unknown)",
      sorted(Counter(map(status,all5)).items()))
print("eight-index core's five-subset witness counts",
      sorted(Counter(map(status,combinations(B,5))).items()))
d=min(shape(F)[-1] for F in all5)
for F in all5:
    if shape(F)[-1]==d:
        print("minimum-diameter five-subset",F,"primitive shape",shape(F),
              "witnesses (a,q)",[witness[F,s] for s in (-1,1) if (F,s) in witness])
```
