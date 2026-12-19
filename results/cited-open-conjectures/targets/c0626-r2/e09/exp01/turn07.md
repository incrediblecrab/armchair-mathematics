```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[v] = "2"
import time, hashlib
from functools import lru_cache
from math import factorial, prod
import numpy as np

start = time.monotonic()
m, S, root = 3, 5**9, 5**8

@lru_cache(None)
def comps(n, k=5):
    if k == 1: return [(n,)]
    return [(i,)+u for i in range(n+1) for u in comps(n-i,k-1)]

def deg(c): return sum(i*v for i,v in enumerate(c))

@lru_cache(None)
def move(c,a,b):
    d = [0]*5
    for i,x in enumerate(c): d[(i*a+b)%5] = x
    return tuple(d)

class Block:
    def __init__(self,n):
        self.L = L = comps(n)
        self.deg = np.array([deg(c)%5 for c in L])
        self.mass = np.array([factorial(n)//prod(map(factorial,c)) for c in L],dtype=np.int64)
        self.lookup = look = {}
        reps = []
        for c in L:
            if c in look: continue
            j = len(reps)
            reps.append(c)
            for a in range(1,5):
                for b in range(5): look[move(c,a,b)] = (j,pow(a,-1,5),b)
        ids = [{c:i for i,c in enumerate(comps(h))} for h in range(n+1)]
        step = [[np.array([ids[h+1][c[:a]+(c[a]+1,)+c[a+1:]] for c in comps(h)])
                 for a in range(5)] for h in range(n)]
        self.K = np.empty((len(reps),len(L),5),dtype=np.int64)
        stack, prev = [np.array([[1,0,0,0,0]],dtype=np.int64)], ()
        for w,j in sorted((tuple(i for i,t in enumerate(c) for _ in range(t)),j) for c,j in zip(reps,range(len(reps)))):
            h = next((h for h in range(len(prev)) if prev[h]!=w[h]),len(prev))
            del stack[h+1:]
            for k in range(h,n):
                U = np.zeros((len(comps(k+1)),5),dtype=np.int64)
                for a in range(5): U[step[k][a]] += np.roll(stack[-1],w[k]*a%5,axis=1)
                stack.append(U)
            self.K[j] = stack[-1]
            prev = w

    def vals(self,c,idx):
        j,ai,b = self.lookup[c]
        return self.K[j,idx[:,None],((np.arange(5)-b*self.deg[idx,None])*ai)%5]

A,B = Block(m),Block(17-m)
pairs = []
for i,c in enumerate(A.L):
    for j,d in enumerate(B.L):
        if (A.deg[i]+B.deg[j])%5: continue
        orb = {(move(c,a,0),move(d,a,0)) for a in range(1,5)}
        if (c,d)!=min(orb): continue
        bad = any(y[4]==0 and deg(x)+deg(y) in (5,30) for x,y in orb)
        pairs.append((i,j,len(orb),bad))
i0 = next(k for k,(i,j,*_) in enumerate(pairs) if A.L[i][0]+B.L[j][0]==17)
volume = np.array([s*A.mass[i]*B.mass[j] for i,j,s,_ in pairs])
assert int(volume.sum())==root**2 and volume[i0]==1
allowed = np.flatnonzero([not bad for *_,bad in pairs])
p0 = int(np.flatnonzero(allowed==i0)[0])
ia,ib,ss = np.array([pairs[k][:3] for k in allowed]).T
mult = A.mass[ia]*B.mass[ib]
K = np.empty((len(pairs),len(allowed)),dtype=np.int64)
N = np.empty(K.shape,dtype=np.float32)
sq = np.sqrt(volume)
sqP = sq[allowed]
for h,(i,j,*_) in enumerate(pairs):
    x,y = A.vals(A.L[i],ia),B.vals(B.L[j],ib)
    K[h] = ss*(5*(x*y[:,[0,4,3,2,1]]).sum(axis=1)-mult)
    N[h] = K[h]*(sq[h]/(4*root*sqP))
assert np.array_equal(K[i0],4*volume[allowed])
assert np.array_equal(K[:,p0],np.full(len(pairs),4))
# On H={sum of digits=0}, dot product is nondegenerate since 5 does not
# divide 17. The unitary Fourier transform restricted to scalar-invariant
# block composition functions is real; N consists of its allowed columns.
test = np.random.default_rng(42).standard_normal(len(allowed)).astype(np.float32)
err = np.linalg.norm(N.T@(N@test)-test)/np.linalg.norm(test)
assert err<1e-4
print("m, all orbits, allowed incl. zero, isometry error, build seconds:",
      m,len(pairs),len(allowed),err,round(time.monotonic()-start,2),flush=True)

def exact(x):
    u = [max(0,round(float(a)*10**21/b)) for a,b in zip(x,sqP)]
    u[p0] = 0
    T = sum(int(v)*a for v,a in zip(volume[allowed],u))
    if not T: return
    # |K_ji| <= 4*volume_i; each base-10000 chunk dot fits in int64.
    assert 4*root**2*9999 < 2**63
    F = np.zeros(len(pairs),dtype=object)
    digits = u.copy()
    place = 1
    while any(digits):
        F += (K@np.array([a%10000 for a in digits],dtype=np.int64)).astype(object)*place
        digits = [a//10000 for a in digits]
        place *= 10000
    low = 4*T+(S-1)*min(F)
    assert 4*T+(S-1)*F[i0]==4*T*S
    print("exact T, least Fourier numerator, positive allowed nonzero:",T,low,sum(a>0 for a in u),flush=True)
    if low>=0:
        print("EXACT split feasible at m =",m,"SHA256:",
              hashlib.sha256(",".join(map(str,u)).encode()).hexdigest(),flush=True)
        return True

z = N[:,p0].copy()
target = 5.35
z[i0] = target
best = -np.inf
for it in range(1,20001):
    d = np.maximum(z,0)
    d[i0] = target
    x = np.maximum(N.T@(2*d-z),0)
    x[p0] = 1
    y = N@x
    z += y-d
    if it<=4 or it%25==0:
        T = float(np.dot(sqP,x))-1
        if T>0:
            # Scale nonzero primal coefficients to the requested mass S-1.
            least = 1+(S-1)/T*(float(np.min(root*y/sq))-1)
            best = max(best,least)
            if it<=4 or it in (25,100,500,2000,5000) or least>0.001:
                print("iteration, relaxed size/root, least scaled Fourier, seconds:",
                      it,round((T+1)/root,6),round(least,7),round(time.monotonic()-start,2),flush=True)
            if least>0.001 and exact(x): break
    if time.monotonic()-start>273:
        print("time budget, last iteration, best numerical margin:",it,best,flush=True)
        break
```
