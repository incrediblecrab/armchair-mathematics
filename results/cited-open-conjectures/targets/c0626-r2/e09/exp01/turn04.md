```python
from math import factorial, prod
from functools import lru_cache
import hashlib, time
import numpy as np
from scipy.optimize import linprog
from threadpoolctl import threadpool_limits

threadpool_limits(1)
start = time.monotonic()
m, S = 2, 5**9

@lru_cache(None)
def comps(n, k=5):
    if k == 1:
        return [(n,)]
    return [(i,)+u for i in range(n+1) for u in comps(n-i,k-1)]

def deg(c):
    return sum(i*v for i,v in enumerate(c))

def move(c,a,b):
    d = [0]*5
    for i,x in enumerate(c):
        d[(i*a+b)%5] = x
    return tuple(d)

class Block:
    def __init__(self,n):
        self.L = L = comps(n)
        self.deg = np.array([deg(c)%5 for c in L])
        self.mass = np.array([factorial(n)//prod(map(factorial,c)) for c in L], dtype=np.int64)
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

    def vals(self, c, idx):
        j,ai,b = self.lookup[c]
        return self.K[j,idx[:,None],((np.arange(5)-b*self.deg[idx,None])*ai)%5]

A,B = Block(m),Block(17-m)
pairs = []
for i,c in enumerate(A.L):
    for j,d in enumerate(B.L):
        if (deg(c)+deg(d))%5: continue
        orb = {(move(c,a,0),move(d,a,0)) for a in range(1,5)}
        if (c,d)!=min(orb): continue
        bad = any(y[4]==0 and deg(x)+deg(y) in (5,30) for x,y in orb)
        tot = min(tuple(x[k]+y[k] for k in range(5)) for x,y in orb)
        pairs.append((i,j,len(orb),bad,tot))
# Since 17 is invertible mod 5, each affine dual orbit has a unique
# translation of digit sum zero, up to scaling. Its index is also in pairs.
zero = next(h for h,(i,j,*_) in enumerate(pairs) if A.L[i][0]+B.L[j][0]==17)
p = [v for h,v in enumerate(pairs) if h!=zero and not v[3]]
ii,jj,ss = (np.array([v[k] for v in p]) for k in range(3))
mult = A.mass[ii]*B.mass[jj]
dual = [v for h,v in enumerate(pairs) if h!=zero]
M = np.empty((len(dual),len(p)),dtype=np.int64)
for h,(i,j,*_) in enumerate(dual):
    av,bv = A.vals(A.L[i],ii),B.vals(B.L[j],jj)
    M[h] = 5*(av*bv[:,[0,4,3,2,1]]).sum(axis=1)-mult
print("m, all orbits, forbidden, allowed nonzero, build sec:",m,len(pairs),
      sum(v[3] for v in pairs),len(p),round(time.monotonic()-start,2),flush=True)

for gran in (0,1,2):
    # First try per-word masses constant on the allowed part of each
    # ordinary orbit. Last pass permits every two-block orbit separately.
    keys = [(v[4], () if gran==0 else (A.L[v[0]][0],) if gran==1 else (h,))
            for h,v in enumerate(p)]
    names = {k:i for i,k in enumerate(sorted(set(keys)))}
    ids = np.array([names[k] for k in keys])
    order = np.argsort(ids,kind="stable")
    off = np.r_[0,np.flatnonzero(np.diff(ids[order]))+1]
    mass = np.add.reduceat((mult*ss)[order],off)
    K = np.add.reduceat((M[:,order]*ss[order]),off,axis=1)
    H = (K/(4*mass))*(S-1)
    # q is a probability distribution over allowed nonzero buckets.
    # Maximize the worst Fourier value of delta_0+(S-1)*q.
    # Separation is over ALL nonconstant dual orbits after every solve.
    active = np.argsort(H.mean(axis=1))[:90]
    for it in range(60):
        res = linprog(np.r_[np.zeros(len(mass)),-1.],
                      A_ub=np.column_stack((-H[active],np.ones(len(active)))),
                      b_ub=np.ones(len(active)), A_eq=[np.r_[np.ones(len(mass)),0.]],
                      b_eq=[1.],bounds=[(0,None)]*len(mass)+[(None,0.2)],
                      method="highs-ds",options={"dual_feasibility_tolerance":1e-8,
                                                  "primal_feasibility_tolerance":1e-8,
                                                  "time_limit":65})
        if not res.success:
            print("solver:",res.message,flush=True)
            break
        q = res.x[:-1]
        margins = 1+H@q
        if margins.min()>1e-7:
            Q=10**25
            u=[max(0,round(float(x)*Q/int(z))) for x,z in zip(q,mass)]
            T=sum(int(z)*a for z,a in zip(mass,u))
            used=[k for k,a in enumerate(u) if a]
            low=min(4*T+(S-1)*sum(int(row[k])*u[k] for k in used) for row in K)
            assert T>0 and low>=0
            print("EXACT split feasible: granularity,buckets,positive,T,min Fourier numerator:",
                  gran,len(mass),len(used),T,low,flush=True)
            print("certificate SHA256 (comma-separated integer per-word weights):",
                  hashlib.sha256(",".join(map(str,u)).encode()).hexdigest())
            raise SystemExit
        if res.x[-1]<-1e-7:
            print("negative restricted optimum upper bound (numerical only):",
                  gran,len(mass),res.x[-1],flush=True)
            if gran==2:
                # A nonnegative mixture of these dual characters is negative
                # enough on EVERY allowed nonzero primal orbit.
                lam=[max(0,round(-float(x)*10**23)) for x in res.ineqlin.marginals]
                used=[k for k,x in enumerate(lam) if x]
                den=sum(lam)
                num=max(4*int(mass[b])*den+(S-1)*sum(lam[k]*int(K[active[k],b]) for k in used)
                        for b in range(len(mass)))
                print("full LP exact infeasibility sign-check numerator:",num,flush=True)
                if den>0 and num<0:
                    print("certificate (dual row index, multiplier):",[(int(active[k]),lam[k]) for k in used])
            break
        new=np.flatnonzero(margins<res.x[-1]-1e-7)
        new=np.setdiff1d(new,active)
        if not len(new): break
        active=np.r_[active,new[np.argsort(margins[new])[:90]]]
    print("granularity,active rows,elapsed:",gran,len(active),round(time.monotonic()-start,2),flush=True)
```
