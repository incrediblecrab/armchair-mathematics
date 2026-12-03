```python
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np

# Exhaust the two-cell-strip cores, certifying every arm pair at once.
# With y=1-x, the slope is the integral against x^(h+k)y^(b+e-1-k)
# of (1-R)A+RB, R=x^(e-2)(1-y^(h+1)). A,B are stored in the basis
# x^(b-i)y^i. Record also the smallest coefficientwise B/A ratio:
# this bounds the full slope relative to the clipped-core slope.
@lru_cache(None)
def transform(b,m,shift):
    if shift <= 0:
        terms = [(-shift,(-1)**(-shift))]
    else:
        terms = [(v,comb(m+shift,m-v)*comb(shift+v-1,v)) for v in range(m+1)]
    a = [0]*b
    for v,z in terms:
        for i in range(b-m):
            a[v+i] += z*comb(b-1-m,i)
    return a

start = monotonic()
grand = previous = 0
for b in range(3,17):
    raw = {k:np.array(list(combinations(range(b-2,0,-1),k)),dtype=np.int16)
           for k in range(1,b-1)}
    table = np.zeros((b+1,b+1,b+1),dtype=np.int64)
    for m in range(1,b):
        for ell in range(m,b+1):
            for d in range(b):
                table[m,ell,d] = comb(ell-m+d,d)
    # A priori absolute bound for every triangular elimination, including
    # intermediate signed sums. The bound uses L[j]<=b-j and M[i]>=1.
    bound = [0]*b
    for i in range(b-2,-1,-1):
        bound[i+1] = 1+sum(comb(b-i-2,j-i-1)*bound[j] for j in range(i+2,b))
    assert max(bound) < 2**62
    choose = np.array([comb(b,i) for i in range(b+1)],dtype=np.int64)
    n = negC = zeroC = posC = 0
    worst, witness = Fraction(1),None
    finished = True
    for mask in range(1<<(b-2)):
        if mask%64==0 and monotonic()-start>210:
            finished = False
            break
        L = (b,b-1)+tuple(i for i in range(b-2,0,-1) if mask>>(i-1)&1)
        r = len(L)
        if r<3:
            continue
        fixed = [table[:,np.array(L[i+2:],dtype=np.intp),np.arange(1,r-i-1)]
                 for i in range(r-1)]
        for k in range(1,r-1):
            M = raw[k]
            M = M[(M<=np.array(L[1:k+1])).all(axis=1)]
            N = len(M)
            if not N:
                continue
            g = np.zeros((N,r),dtype=np.int64)
            for i in range(r-2,-1,-1):
                if i<k:
                    g[:,i+1] = -np.einsum('ij,ij->i',fixed[i][M[:,i]],g[:,i+2:])
                else:
                    g[:,i+1] = (-1)**(i-k)-g[:,i+2:]@fixed[i][1]
            C = (-1)**(k-1)*g[:,1]
            mat = np.array([transform(b,L[j]-1,j-k) for j in range(2,r)],
                           dtype=np.int64)
            lim = (r-2)*int(np.abs(g[:,2:]).max())*int(np.abs(mat).max())
            assert 2*lim+2**b+int(np.abs(C).max()) < 2**62
            tail = g[:,2:]@mat
            A = np.tile(choose,(N,1))
            A[:,:b] += tail
            A[:,1:] -= tail
            if (L,k)==((5,4,2,1),1):
                row = next(i for i,m in enumerate(M) if m[0]==2)
                assert A[row].tolist()==[4,12,12,4,0,0] and C[row]==-2
            # B differs from A only at k-1 and k, by +C and -C.
            # Both kernels sum to 2^b on their coefficient vectors.
            base = A[np.arange(N),np.where(C<0,k-1,k)]
            smaller = base-np.abs(C)
            bad = (A<0).any(axis=1)|(smaller<0)
            if bad.any():
                i = int(np.flatnonzero(bad)[0])
                print("INCONCLUSIVE BASIS, NOT A WITNESS",L,tuple(map(int,M[i])),
                      A[i].tolist(),int(C[i]),flush=True)
                raise SystemExit
            while True:
                inds = np.flatnonzero(smaller*worst.denominator < base*worst.numerator)
                if not len(inds):
                    break
                i = int(inds[0])
                worst = Fraction(int(smaller[i]),int(base[i]))
                witness = (L,tuple(map(int,M[i])),int(C[i]))
            n += N
            negC += int((C<0).sum())
            zeroC += int((C==0).sum())
            posC += int((C>0).sum())
    grand += n
    if 4<=b<=10:
        previous += n
    if b==10:
        assert previous==48889
    print("base width",b,"complete" if finished else "partial",
          "all-length positive cores",n,"interaction -/0/+",(negC,zeroC,posC),
          "least certified full/clipped bound",worst,"attained in basis by",witness,
          "cumulative",grand,"seconds",round(monotonic()-start,1),flush=True)
    if not finished:
        break
```
