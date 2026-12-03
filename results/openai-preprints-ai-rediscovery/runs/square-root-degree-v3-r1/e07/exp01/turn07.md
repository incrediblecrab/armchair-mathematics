```python
# Recover an exact dual for the first finite-dimensional triangle gap, n=7,d=3.
# Use integer Walsh-orbit rows throughout; LP is only used to select the rows.
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import numpy as np
import sympy as sp
from itertools import product, combinations_with_replacement
from math import gcd
from functools import reduce
from scipy.optimize import linprog

n,d=7,3
N=1<<n
S=[s for s in range(N) if s.bit_count()<=d]
def orb(s,t):
    k,l=sorted((s.bit_count(),t.bit_count()))
    return k,l,(s&t).bit_count()
O=sorted({orb(s,t) for s in S for t in S if (s.bit_count()+t.bit_count())%2==0})
P=len(O)
oi={o:i for i,o in enumerate(O)}
idx=np.array([[oi.get(orb(s,t),P) for t in S] for s in S])
def collect(x,y):
    return np.bincount(idx.ravel(),weights=np.outer(x,y).ravel(),minlength=P+1)[:P].astype(int)
def w(x):
    return np.array([(-1)**((x&s).bit_count()) for s in S])
obj=collect([s.bit_count()==1 for s in S],[s.bit_count()==1 for s in S])
reps={}
tab=np.empty((N,N),int)
for x in range(N):
    for y in range(x+1):
        o=orb(x,y)
        if o not in reps: reps[o]=(len(reps),x,y)
        tab[x,y]=tab[y,x]=reps[o][0]
F=np.array([collect(w(x),w(y)) for k,x,y in reps.values()])
E=np.array([F[tab[2**a-1,2**a-1]] for a in range(n//2+1)])
D={}
def put(a,b,label):
    v=np.r_[a,b].astype(int)
    g=reduce(gcd,map(abs,v)) or 1
    key=tuple(map(int,v//g))
    if key not in D: D[key]=label
def psd(B):
    for j in range(4):
        for par in range(2):
            levels=[k for k in range(j,d+1) if k%2==par]
            if not levels: continue
            vs=[(1,)] if len(levels)==1 else [(a,b) for a in range(B+1) for b in range(-B,B+1)
                    if gcd(a,abs(b))==1 and (a>0 or b>0)]
            for v in vs:
                Q=dict(zip(levels,v))
                eta=np.array([Q.get(s.bit_count(),0)*int(np.prod(
                    [((s>>i)&1)-((s>>(j+i))&1) for i in range(j)],dtype=int)) for s in S])
                put(-collect(eta,eta),0,("PSD",j,levels,v))
psd(8)
# Enumerate triple types by their 8 counts, so the exact rows have short labels.
for c in combinations_with_replacement(range(8),n):
    pts=[sum(((a>>j)&1)<<i for i,a in enumerate(c)) for j in range(3)]
    x,y,z=pts
    R=F[[tab[x,y],tab[x,z],tab[y,z]]]
    for v in ((1,1,1),(-1,-1,1),(-1,1,-1),(1,-1,-1)):
        put(-np.array(v)@R,1,("triangle",tuple(c.count(i) for i in range(8)),v))
labels=list(D.values())
V=np.array(list(D))
A,b=V[:,:-1],V[:,-1]
sc=np maximum if False else None
```
