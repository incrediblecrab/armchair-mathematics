```python
from pathlib import Path
import math, time
import numpy as np
from scipy.linalg import null_space
from scipy.optimize import linprog
from threadpoolctl import threadpool_limits

work = next(Path(".").glob("pm2_flags_*/tables.npz")).parent
d = np.load(work/"tables.npz")
den = int(d["den"])
T = d["T"]/den
multi = d["multi"].astype(bool)
N = len(T)
C = [d[f"C{i}"].astype(float)/den for i in range(len(d["blocks"]))]
V = [d[f"v{i}"].astype(int) for i in range(len(C))]
L = d["L"].T/den
basis = []
for c,v in zip(C,V):
    active = np.any(c != 0, axis=(0,2))
    E = np.eye(len(v))[:,active]
    basis.append(E@null_space(v[active][None,:]) if np.any(v[active]) else E)
CP = [np.ascontiguousarray((E.T@c@E).reshape(N,-1).T) for c,E in zip(C,basis)]
print("compressed block sizes", [E.shape[1] for E in basis],flush=True)

cols, ids, vecs, seen = [], [], [], set()
def add(i,x):
    x=np.array(x,dtype=np.int64)
    g=math.gcd(*map(int,x))
    if not g: return
    x//=g
    if x[np.flatnonzero(x)[0]]<0: x=-x
    key=(i,tuple(x))
    if key in seen: return
    seen.add(key)
    raw=np.einsum("i,gij,j->g",x,d[f"C{i}"],x,optimize=False)
    scale=np.max(np.abs(raw))
    if scale:
        cols.append(raw/float(scale))
        ids.append(i)
        vecs.append(x)
def rounded(i,z,level):
    v=V[i]
    x=np.rint(z*(level/np.max(np.abs(z)))).astype(int)
    if np.any(v):
        j=np.argmax(v)
        err=v@x
        if err:
            x*=v[j]
            x[j]-=err
    add(i,x)
Ci_int = [d[f"C{i}"] for i in range(len(C))]
# Cache integer tables so adding a direction never rereads the archive.
def add(i,x):
    x=np.array(x,dtype=np.int64)
    g=math.gcd(*map(int,x))
    if not g: return
    x//=g
    if x[np.flatnonzero(x)[0]]<0: x=-x
    key=(i,tuple(x))
    if key in seen: return
    seen.add(key)
    raw=np.einsum("i,gij,j->g",x,Ci_int[i],x,optimize=False)
    scale=np.max(np.abs(raw))
    if scale:
        cols.append(raw/float(scale))
        ids.append(i)
        vecs.append(x)

def save():
    padded=np.zeros((len(ids),max(map(len,V))),dtype=np.int64)
    for j,x in enumerate(vecs): padded[j,:len(x)]=x
    np.savez_compressed(work/"cuts.npz", ids=np.array(ids),vecs=padded)

with threadpool_limits(limits=1):
    for i,E in enumerate(basis):
        proj=E@E.T
        for z in proj:
            if max(abs(z))>1.e-9: rounded(i,z,16)
    start=time.monotonic()
    target=T-0.0004*(~multi)
    for step in range(110):
        A=np.vstack([L,*cols])
        res=linprog(target,A_ub=-A,b_ub=np.zeros(len(A)),A_eq=np.ones((1,N)),
                    b_eq=[1],bounds=(0,None),method="highs-ds")
        if not res.success:
            print("LP status",res.message,flush=True)
            break
        p=res.x
        old=len(cols)
        lowest=0
        for i,E in enumerate(basis):
            k=E.shape[1]
            if not k: continue
            S=(CP[i]@p).reshape(k,k)
            val,Z=np.linalg.eigh(S)
            lowest=min(lowest,val[0])
            for j in np.flatnonzero(val < -1e-9):
                z=E@Z[:,j]
                for level in ((3,16) if val[j]<-1e-6 else (64,)):
                    rounded(i,z,level)
        if step%5==0 or len(cols)==old or res.fun > -1e-9:
            print(step,"opt",res.fun,"cuts",len(cols),"min eig",lowest,
                  "nonmulti mass",p[~multi].sum(),"seconds",round(time.monotonic()-start,1),flush=True)
        if res.fun > -1e-9 or len(cols)==old or time.monotonic()-start>120:
            break
    save()
    np.save(work/"dual.npy",p)
print("saved",work,flush=True)
```
