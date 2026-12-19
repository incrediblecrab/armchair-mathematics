```python
from os import environ
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    environ[name] = "2"
from functools import lru_cache
from math import factorial, prod
import hashlib
import numpy as np

# Deterministic rational certificate at m=7, with no numerical LP solution
# or floating-point rounding decision needed to reconstruct the weights.
@lru_cache(None)
def comps(n, k=5):
    return [(n,)] if k == 1 else [(i,)+u for i in range(n+1) for u in comps(n-i,k-1)]

class Block:
    def __init__(self,n,reduce):
        levels = [comps(h) for h in range(n+1)]
        ids = [{c:i for i,c in enumerate(l)} for l in levels]
        self.L = L = np.array(levels[n])
        self.mass = np.array([factorial(n)//prod(map(factorial,c)) for c in levels[n]])
        self.deg = L @ np.arange(5)
        self.perm = np.empty((20,len(L)),dtype=int)
        for t,(a,b) in enumerate((a,b) for a in range(1,5) for b in range(5)):
            order = np.argsort((a*np.arange(5)+b)%5)
            self.perm[t] = [ids[n][tuple(c)] for c in L[:,order]]
        self.tr = self.perm.argmin(axis=0)
        reps,self.rid = np.unique(self.perm.min(axis=0),return_inverse=True)
        if not reduce: reps = np.arange(len(L))
        step = [[np.array([ids[h+1][c[:a]+(c[a]+1,)+c[a+1:]] for c in levels[h]])
                 for a in range(5)] for h in range(n)]
        self.K = K = np.empty((len(reps),len(L),5),dtype=np.int64)
        stack,prev = [np.array([[1,0,0,0,0]],dtype=np.int64)],()
        for word,k in sorted((tuple(np.repeat(np.arange(5),L[i])),k) for k,i in enumerate(reps)):
            h = next((h for h in range(len(prev)) if prev[h]!=word[h]),len(prev))
            del stack[h+1:]
            for l in range(h,n):
                U = np.zeros((len(levels[l+1]),5),dtype=np.int64)
                for a in range(5):
                    U[step[l][a]] += np.roll(stack[-1],int(a*word[l]%5),axis=1)
                stack.append(U)
            K[k] = stack[-1]
            prev = word
        assert np.all(K.sum(axis=2)==self.mass)

A,B = Block(7,False),Block(10,True)
na,nb = len(A.L),len(B.L)
i,j = np.nonzero((A.deg[:,None]+B.deg)%5==0)
canon = np.minimum.reduce([A.perm[t,i]*nb+B.perm[t,j] for t in (0,5,10,15)])
reps,oid,sz = np.unique(canon,return_inverse=True,return_counts=True)
u,v = np.divmod(reps,nb)
bad = np.zeros(len(reps),dtype=bool)
np.logical_or.at(bad,oid,(B.L[j,4]==0) & np.isin(A.deg[i]+B.deg[j],[5,30]))
zero = int(np.flatnonzero(A.L[u,0]+B.L[v,0]==17)[0])
vol = sz*A.mass[u]*B.mass[v]
root,S,Q = 5**8,5**9,4*5**19
assert int(vol.sum())==root**2 and vol[zero]==1 and not bad[zero]
da,db = A.perm[B.tr[v],u],B.rid[v]
SA = [np.ascontiguousarray(A.K[:,:,r],dtype=float) for r in range(5)]
SB = [np.ascontiguousarray(B.K[:,:,(-r)%5].T,dtype=float) for r in range(5)]
W = np.zeros((na,nb))
assert 9999*root**2<2**53

def numerator(w):
    # For y in H, compute 5*sum_{x.y=0} w(x) - sum_{x in H} w(x).
    # All block dot products on signed base-10000 digits are exact in
    # binary64: the sum of absolute contributions is at most 9999*|H|.
    digits = np.abs(w)
    sign = np.sign(w)
    place = 1
    N = np.zeros(len(vol),dtype=object)
    while np.any(digits):
        d = (digits%10000)*sign
        W[i,j] = d[oid]
        Z = sum(sa @ (W @ sb) for sa,sb in zip(SA,SB))[da,db].astype(np.int64)
        T = int(vol @ d)
        assert Z[zero]==T
        N += (5*Z-T).astype(object)*place
        place *= 10000
        digits //= 10000
    return N

def F(w):
    return ((numerator(w)+2*root)//(4*root)).astype(np.int64)

z = np.full(len(vol),Q//root,dtype=np.int64)
target = 21*Q//4
z[zero] = target
for it in range(1,91):
    d = np.maximum(z,0)
    d[zero] = target
    x = np.maximum(F(2*d-z),0)
    x[bad] = 0
    x[zero] = Q
    z += F(x)-d
    if it not in (30,45,60,90): continue
    w = x.copy()
    w[zero] = 0
    T = sum(int(a)*int(b) for a,b in zip(w,vol))
    N = numerator(w)
    assert N[zero]==4*T
    M = 4*T+(S-1)*min(N)
    print("iteration,Q,positive weights,T,min character numerator,certificate margin:",
          it,Q,np.count_nonzero(w),T,min(N),M,flush=True)
    if M>0:
        print("Exact rational per-word function: f(0)=1; f(x)=(5^9-1)*w(x)/T otherwise.")
        print("Forbidden orbit count:",int(bad.sum()),"of",len(vol))
        print("weights SHA256:",hashlib.sha256(",".join(map(str,w)).encode()).hexdigest())
        break
```
