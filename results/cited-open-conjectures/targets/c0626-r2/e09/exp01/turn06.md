```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[v] = "1"
from functools import lru_cache
from math import factorial, prod
import time, hashlib
import numpy as np
from scipy.optimize import linprog

start = time.monotonic()
S = 5**9

@lru_cache(None)
def comps(n, k=5):
    if k == 1:
        return [(n,)]
    return [(i,)+u for i in range(n+1) for u in comps(n-i,k-1)]

def deg(c):
    return sum(i*v for i,v in enumerate(c))

@lru_cache(None)
def move(c,a,b):
    d = [0]*5
    for i,x in enumerate(c):
        d[(i*a+b)%5] = x
    return tuple(d)

class Block:
    def __init__(self,n):
        self.L = L = comps(n)
        self.deg = np.array([deg(c)%5 for c in L])
        self.mass = np.array([factorial(n)//prod(map(factorial,c)) for c in L],dtype=np.int64)
        self.lookup = look = {}
        self.reps = reps = []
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
        prev = ()
        stack = [np.array([[1,0,0,0,0]],dtype=np.int64)]
        for w,j in sorted((tuple(i for i,t in enumerate(c) for _ in range(t)),j) for j,c in enumerate(reps)):
            h = next((h for h in range(len(prev)) if prev[h]!=w[h]),len(prev))
            del stack[h+1:]
            for k in range(h,n):
                U = np.zeros((len(comps(k+1)),5),dtype=np.int64)
                for a in range(5):
                    U[step[k][a]] += np.roll(stack[-1],w[k]*a%5,axis=1)
                stack.append(U)
            self.K[j] = stack[-1]
            prev = w
        assert np.all(self.K.sum(axis=2)==self.mass)

    def vals(self,c):
        j,ai,b = self.lookup[c]
        return self.K[j,np.arange(len(self.L))[:,None],((np.arange(5)-b*self.deg[:,None])*ai)%5]

def trial(m):
    A,B = Block(m),Block(17-m)
    p = []
    bad = 0
    for i,c in enumerate(A.L):
        for j,d in enumerate(B.L):
            if (A.deg[i]+B.deg[j])%5: continue
            orb = {(move(c,a,0),move(d,a,0)) for a in range(1,5)}
            if (c,d)!=min(orb) or c[0]+d[0]==17: continue
            if any(y[4]==0 and deg(x)+deg(y) in (5,30) for x,y in orb):
                bad += 1
                continue
            key = min(tuple(x[k]+y[k] for k in range(5)) for x,y in orb)
            p.append((i,j,len(orb),key))
    keys = sorted({v[3] for v in p})
    names = {k:i for i,k in enumerate(keys)}
    nb = len(keys)
    ii,jj,ss = (np.array([v[k] for v in p]) for k in range(3))
    bi = np.array([names[v[3]] for v in p])
    mass = np.zeros(nb,dtype=np.int64)
    np.add.at(mass,bi,ss*A.mass[ii]*B.mass[jj])
    # For each big-block dual representative, contract all small-block
    # character sums at once. All summands are integers and every partial
    # dot product is nonnegative and at most 5^17, so binary64 is exact.
    small = np.stack([A.vals(c).ravel() for c in A.L]).astype(float)
    ix = ii*nb+bi
    rows = []
    for h,d in enumerate(B.reps):
        stab = [(a,b) for a in range(1,5) for b in range(5) if move(d,a,b)==d]
        use = [i for i,c in enumerate(A.L)
               if c==min(move(c,a,b) for a,b in stab)
               and not any(c[r]+d[r]==17 for r in range(5))]
        W = np.empty((len(A.L),5,nb))
        for r in range(5):
            W[:,r,:] = np.bincount(ix,weights=ss*B.K[h,jj,(-r)%5],
                                    minlength=len(A.L)*nb).reshape(len(A.L),nb)
        rows.append((5*(small[use]@W.reshape(-1,nb))).astype(np.int64)-mass)
    K = np.vstack(rows)
    assert len(K)==bad+len(p)
    assert (K>=-mass).all() and (K<=4*mass).all()
    H = K*((S-1)/(4.*mass))
    print("m, forbidden, allowed nonzero, buckets, dual rows:",m,bad,len(p),nb,len(K),flush=True)
    active = np.argsort(H.mean(axis=1))[:120]
    for it in range(60):
        if time.monotonic()-start>258:
            print("time budget at m, iteration:",m,it,flush=True)
            return False
        res = linprog(np.r_[np.zeros(nb),-1.],
                      A_ub=np.column_stack((-H[active],np.ones(len(active)))),
                      b_ub=np.ones(len(active)), A_eq=[np.r_[np.ones(nb),0.]], b_eq=[1.],
                      bounds=[(0,None)]*nb+[(None,.4)],method="highs-ds",
                      options={"dual_feasibility_tolerance":1e-8,"primal_feasibility_tolerance":1e-8,
                               "time_limit":25})
        if not res.success:
            print(res.message,flush=True)
            return False
        q = res.x[:-1]
        margins = 1+H@q
        if margins.min()>1e-7:
            Q = 10**25
            u = [max(0,round(float(x)*Q/int(z))) for x,z in zip(q,mass)]
            T = sum(int(z)*a for z,a in zip(mass,u))
            used = [i for i,x in enumerate(u) if x]
            F = K[:,used].astype(object) @ np.array([u[i] for i in used],dtype=object)
            low = 4*T+(S-1)*min(F)
            assert T>0 and low>=0
            print("EXACT feasible: iterations, positive buckets, T, min Fourier numerator:",
                  it+1,len(used),T,low,flush=True)
            print("weights digest:",hashlib.sha256(",".join(map(str,u)).encode()).hexdigest(),flush=True)
            return True
        if res.x[-1]<-1e-7:
            print("bucket ansatz fails (numerical, not an exclusion):",
                  res.x[-1],"iteration",it+1,flush=True)
            return False
        new = np.setdiff1d(np.flatnonzero(margins<res.x[-1]-1e-7),active)
        if not len(new):
            print("stalled:",margins.min(),flush=True)
            return False
        active = np.r_[active,new[np.argsort(margins[new])[:120]]]
    return False

for m in range(3,8):
    if not trial(m): break
    print("elapsed seconds:",round(time.monotonic()-start,2),flush=True)
```
