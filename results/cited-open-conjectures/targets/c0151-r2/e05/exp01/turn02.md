```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from pathlib import Path
work = Path("/tmp/k5-edge-flag-p2rvdhnm")
script = r'''
import time, pickle
from math import gcd
from functools import reduce
from itertools import product
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

work = Path("/tmp/k5-edge-flag-p2rvdhnm")
d = np.load(work/"data.npz")
keys = list(map(str,d["blocks"]))
G = [d["G"+k] for k in keys]
I,J,E,A = (d[k].astype(np.int64) for k in ("I","J","E","A"))
bad = d["bad"]
L = d["L"]
H = len(L)
good = np.flatnonzero(~bad)

# Frequencies of the nine equality classes under six independent T4 colors.
def signature(m):
    deg = [0]*6
    k = 0
    for i in range(6):
        for j in range(i+1,6):
            if (m>>k)&1:
                deg[i]+=1; deg[j]+=1
            k+=1
    return tuple(sorted(6-x for x in deg))
freq = {}
for c in product(range(4),repeat=6):
    s = tuple(sorted(c.count(x) for x in c))
    freq[s] = freq.get(s,0)+1
w = np.zeros(H,dtype=np.int64)
for i in good:
    w[i] = freq[signature(int(d["masks"][i]))]
assert sum(w)==4096 and not np.any(w@L)
assert all(not np.any(np.tensordot(w,g,axes=1)) for g in G)
anchor = int(np.argmax(w))

def target(N,den):
    f = N.reshape(-1)
    return (E*(9*den**2-16*(den*A+f[I])*(den*A+f[J]))).sum(1),16*den**2*720

def kernel(b8=3,c=1):
    u=np.array([0,1,-1,0]); z=np.array([c,1,1,-1])
    return (12-2*b8)*np.outer(u,u)+b8*np.outer(z,z),8

pool = {}
def add(col,info):
    h = reduce(gcd,map(int,abs(col)))
    if h==0: return False
    k=(col//h).astype(np.int64).tobytes()
    if k in pool: return False
    pool[k]=info
    return True
def ray(j,v):
    return add((G[j]@v)@v,(j,tuple(map(int,v))))
def save():
    with (work/"rays.new").open("wb") as f: pickle.dump(pool,f,protocol=4)
    (work/"rays.new").replace(work/"rays.pkl")
def init():
    if (work/"rays.pkl").exists():
        with (work/"rays.pkl").open("rb") as f: pool.update(pickle.load(f))
        return
    for j in range(L.shape[1]): add(L[:,j],(-1,j))
    for j,g in enumerate(G):
        U=np.eye(g.shape[1],dtype=np.int64)
        for i,v in enumerate(U):
            ray(j,v)
            for a in range(i):
                ray(j,v+U[a]); ray(j,v-U[a])
    save()

def rows():
    C=np.frombuffer(b"".join(pool),dtype=np.int64).reshape(-1,H)
    return C,C/np.max(np.abs(C),axis=1)[:,None]

def solve(b8=3,c=1,epsden=100000,seconds=205):
    N,den=kernel(b8,c)
    T,q=target(N,den)
    assert w@T==0
    obj=T/q-bad.astype(float)/epsden
    bounds=[(0,1) if b else (-1,1) for b in bad]
    # The dual variables on equality classes are free. Adding a multiple of
    # w changes no test and no objective; pin one coordinate before boxing.
    bounds[anchor]=(0,0)
    t0=time.monotonic()
    for it in range(150):
        C,F=rows()
        res=linprog(obj,A_ub=csr_matrix(-F),b_ub=np.zeros(len(C)),bounds=bounds,
                    method="highs",options={"time_limit":35.0,"primal_feasibility_tolerance":1e-9,
                                            "dual_feasibility_tolerance":1e-9})
        if not res.success:
            print("LP stopped:",res.message,flush=True); break
        p=res.x
        np.savez(work/"lastdual.npz",p=p,b8=b8,c=c,epsden=epsden)
        if res.fun>=-2e-9:
            active=np.flatnonzero(-res.ineqlin.marginals>1e-12)
            np.savez(work/"fitted.npz",b8=b8,c=c,epsden=epsden,T=T,q=q,
                     active=active,coeff=-res.ineqlin.marginals[active])
            print("NUMERICAL CERTIFICATE; exact recovery needed.",
                  "rays",len(C),"active",len(active),"objective",res.fun,flush=True)
            return "fit"
        before=len(pool)
        worst=0.
        for j,g in enumerate(G):
            M=np.tensordot(p,g,axes=1)
            vals,V=np.linalg.eigh(M)
            worst=min(worst,float(vals[0]))
            for k in np.flatnonzero(vals < -1e-8):
                v=V[:,k]/np.max(abs(V[:,k]))
                # Use integer directions only. Prefer a sparse separating cut,
                # but also retain one accurate approximation of the eigendirection.
                for scales in [(1,2,3,5,8,13,32,128),(31,127,509)]:
                    for s in scales:
                        a=np.rint(s*v).astype(np.int64)
                        col=(g@a)@a
                        if p@col < -2e-9*max(1,np.max(abs(col))):
                            if add(col,(j,tuple(map(int,a)))): break
        save()
        print("iteration",it,"rays",before,"objective",round(res.fun,10),
              "min Gram eigenvalue",round(worst,7),"added",len(pool)-before,
              "seconds",round(time.monotonic()-t0,1),flush=True)
        if len(pool)==before:
            print("Separating dual saved; this need not be a graph.",flush=True)
            return "separated"
        if time.monotonic()-t0>seconds: break
    return "unfinished"

if __name__=="__main__":
    init()
    print("Balanced class weights:",w[good].tolist(),"seed rays:",len(pool),flush=True)
    print("Status:",solve(),flush=True)
'''
(work/"fit.py").write_text(script)
exec(compile(script,str(work/"fit.py"),"exec"))
```
