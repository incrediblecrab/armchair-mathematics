```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[v] = "2"
import time, hashlib
from functools import lru_cache
from math import factorial, prod
import numpy as np

start = time.monotonic()
S, root = 5**9, 5**8

@lru_cache(None)
def comps(n, k=5):
    if k == 1: return [(n,)]
    return [(i,)+u for i in range(n+1) for u in comps(n-i,k-1)]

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
        images = self.perm.min(axis=0)
        reps,self.rid = np.unique(images,return_inverse=True)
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
        chars = np.exp(2j*np.pi*np.arange(5)/5)
        self.F = np.ascontiguousarray((K @ chars)*np.sqrt(self.mass[reps,None]/self.mass)/5**(n/2))

def trial(m):
    A,B = Block(m,False),Block(17-m,True)
    na,nb = len(A.L),len(B.L)
    i,j = np.nonzero((A.deg[:,None]+B.deg)%5==0)
    canon = np.minimum.reduce([A.perm[t,i]*nb+B.perm[t,j] for t in (0,5,10,15)])
    reps,oid,sz = np.unique(canon,return_inverse=True,return_counts=True)
    u,v = np.divmod(reps,nb)
    bad = np.zeros(len(reps),dtype=bool)
    np.logical_or.at(bad,oid,(B.L[j,4]==0) & np.isin(A.deg[i]+B.deg[j],[5,30]))
    zero = int(np.flatnonzero(A.L[u,0]+B.L[v,0]==17)[0])
    vol = sz*A.mass[u]*B.mass[v]
    assert int(vol.sum())==root**2 and vol[zero]==1 and not bad[zero]
    sq,sqsz = np.sqrt(vol),np.sqrt(sz)
    destA,destB = A.perm[B.tr[v],u],B.rid[v]
    assert len(set(zip(destA,destB)))==len(reps)
    X = np.zeros((na,nb),dtype=np.complex128)
    BT = np.ascontiguousarray(B.F.T)

    def fourier(x):
        X[i,j] = (x/sqsz)[oid]
        Y = A.F @ (X @ BT)
        return (np.sqrt(5)*sqsz)*Y.real[destA,destB]

    test = np.random.default_rng(42).standard_normal(len(vol))
    err = np.linalg.norm(fourier(fourier(test))-test)/np.linalg.norm(test)
    assert err<1e-10
    print("m, all orbits, forbidden, allowed incl zero, involution error:",
          m,len(reps),sum(bad),sum(~bad),err,flush=True)

    def exact(x):
        weights = [max(0,round(float(a)*10**21/b)) for a,b in zip(x,sq)]
        weights[zero] = 0
        assert not any(w for w,b in zip(weights,bad) if b)
        T = sum(w*int(b) for w,b in zip(weights,vol))
        digits = weights.copy()
        Z,place = np.zeros(len(vol),dtype=object),1
        # A.K and B.K count words by dot residue. All contractions
        # below are nonnegative integers < 10000*5^16 < 2^53.
        SA = [np.ascontiguousarray(A.K[:,:,r],dtype=float) for r in range(5)]
        SB = [np.ascontiguousarray(B.K[:,:,(-r)%5].T,dtype=float) for r in range(5)]
        W = np.zeros((na,nb))
        while any(digits):
            W[i,j] = np.array([a%10000 for a in digits])[oid]
            C = sum(sa @ (W @ sb) for sa,sb in zip(SA,SB))
            Z += C[destA,destB].astype(np.int64).astype(object)*place
            digits = [a//10000 for a in digits]
            place *= 10000
        assert Z[zero]==T and min(Z)>=0 and max(Z)==T
        low = 4*T+(S-1)*(5*min(Z)-T)
        print("integer check: T, min Fourier numerator, positive weights:",
              T,low,sum(w>0 for w in weights),flush=True)
        if low>=0 and T>0:
            print("EXACT split feasible at",m,"weights SHA256:",
                  hashlib.sha256(",".join(map(str,weights)).encode()).hexdigest(),flush=True)
            return True

    spent = time.monotonic()
    delta = np.zeros(len(vol))
    delta[zero] = 1
    best = -np.inf
    for target,limit in ((5.25,28),(5.025,55)):
        z = fourier(delta)
        z[zero] = target
        for it in range(1,4001):
            d = np.maximum(z,0)
            d[zero] = target
            x = np.maximum(fourier(2*d-z),0)
            x[bad] = 0
            x[zero] = 1
            y = fourier(x)
            z += y-d
            if it<=4 or it%10==0:
                T = np.dot(sq,x)-1
                least = 1+(S-1)/T*(np.min(root*y/sq)-1)
                best = max(best,least)
                if least>1e-6 and exact(x):
                    print("iterations, target, total elapsed:",it,target,round(time.monotonic()-start,2),flush=True)
                    return
            if time.monotonic()-spent>limit or time.monotonic()-start>258: break
        print("target, last iteration, best numerical margin:",target,it,best,flush=True)
        if time.monotonic()-start>258: return

for m in range(4,8):
    if time.monotonic()-start>253: break
    trial(m)
```
