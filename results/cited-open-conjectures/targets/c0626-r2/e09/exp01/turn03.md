```python
from math import factorial, prod
import numpy as np
from scipy.optimize import linprog

def comps(n, k=5):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for t in comps(n-i,k-1):
                yield (i,)+t

def orbit(c, affine=False):
    return {tuple(c[(a*i+b)%5] for i in range(5))
            for a in range(1,5) for b in (range(5) if affine else (0,))}

def deg(c):
    return sum(i*v for i,v in enumerate(c))

n=17
L=[list(comps(h)) for h in range(n+1)]
I=[{c:i for i,c in enumerate(l)} for l in L]
steps=[[np.array([I[h+1][c[:a]+(c[a]+1,)+c[a+1:]] for c in L[h]])
        for a in range(5)] for h in range(n)]
P=[c for c in L[n] if deg(c)%5==0 and c==min(orbit(c))]
D=[c for c in L[n] if c==min(orbit(c,True))]
O=[orbit(c) for c in P]
sz=np.array(list(map(len,O)))
mult=np.array([factorial(n)//prod(factorial(i) for i in c) for c in P],dtype=np.int64)
sel=np.array([I[n][c] for c in P])
i0=next(i for i,c in enumerate(P) if c[0]==n)
j0=next(j for j,c in enumerate(D) if max(c)==n)
M=np.empty((len(P),len(D)),dtype=np.int64)
# Share DP prefixes between dual compositions rather than caching across runs.
items=sorted((tuple(v for v,k in enumerate(d) for _ in range(k)),j)
             for j,d in enumerate(D))
prev=()
stack=[np.array([[1,0,0,0,0]],dtype=np.int64)]
for word,j in items:
    h=next((k for k in range(min(len(prev),n)) if word[k]!=prev[k]),len(prev))
    del stack[h+1:]
    for k in range(h,n):
        U=np.zeros((len(L[k+1]),5),dtype=np.int64)
        for a in range(5):
            U[steps[k][a]]+=np.roll(stack[-1],(a*word[k])%5,axis=1)
        stack.append(U)
    T=stack[-1][sel]
    assert np.array_equal(T.sum(axis=1),mult)
    M[:,j]=5*T[:,0]-mult
    prev=word
assert np.array_equal(M[:,j0],4*mult)
R=M/(4*mult[:,None])
cost=-(np.arange(len(D))==j0).astype(float)
best=None
for m in range(8):
    # Stronger THAN the split LP: no forbidden word for ANY placement of
    # m full sites. Feasibility here implies feasibility for the actual split.
    bad=np.array([any(c[4]<=m and deg(c) in (5,30) for c in o) for o in O])
    res=linprog(cost,A_ub=-R[~bad],b_ub=np.zeros((~bad).sum()),
                A_eq=np.vstack((np.ones(len(D)),R[bad])),
                b_eq=np.r_[1.,np.zeros(bad.sum())],bounds=(0,None),method="highs-ds",
                options={"dual_feasibility_tolerance":1e-9,"primal_feasibility_tolerance":1e-9})
    if not res.success:
        print("m, rows, solver status",m,bad.sum(),res.message,flush=True)
        break
    print("m, forbidden, max formal size (numerical):",m,bad.sum(),-res.fun*5**16,flush=True)
    if -res.fun*5**16 <= 5**9:
        t=np.zeros(len(P))
        t[~bad]=-res.ineqlin.marginals
        t[bad]=res.eqlin.marginals[1:]
        Q=10**30
        v=[round(Q*float(ti)/(4*int(mi))) for ti,mi in zip(t,mult)]
        assert all(v[i]>=0 for i in np.flatnonzero(~bad))
        U=max(int(j==j0)*Q+sum(w*int(M[i,j]) for i,w in enumerate(v) if w)
              for j in range(len(D)))
        print("stronger ordinary model only: exact upper mass",U,"/",Q,
              "below required?",78125*U<Q,flush=True)
        break
    f=R@res.x
    for Q in (100,1000,10**4,10**5,10**6,10**8,10**12,10**16):
        u=[0 if bad[i] or i==i0 else max(0,round(Q*float(f[i]))) for i in range(len(P))]
        T=sum(int(mi)*int(si)*v for mi,si,v in zip(mult,sz,u))
        if not T: continue
        F=[4*T+(5**9-1)*sum(int(sz[i])*int(M[i,j])*v for i,v in enumerate(u) if v)
           for j in range(len(D))]
        if min(F)>=0:
            print("exact feasible: Q,T,min Fourier numerator,nonzero rows:",
                  Q,T,min(F),sum(v>0 for v in u),flush=True)
            best=m,[(i,v) for i,v in enumerate(u) if v]
            break
    else:
        print("No rational feasibility certificate recovered",flush=True)
if best:
    print("strongest certified m and sparse (lexicographic primal orbit index, u):",best)
```
