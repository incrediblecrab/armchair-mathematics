```python
from pathlib import Path
import sys
work=Path("/tmp/ktt3311-1gy0qh91")
sys.path.insert(0,str(work))
import ktt as k
src=r'''
from itertools import combinations
from functools import reduce
from math import gcd
import numpy as np
import sympy as sp
from scipy.optimize import linprog

def infeasible_cert(A):
    lookup={tuple(row):i for i,row in enumerate(A)}
    for i,row in enumerate(A):
        j=lookup.get(tuple(-row))
        if j is not None:
            return [(i,1),(j,1)]
    f=linprog(np.zeros(len(A)),A_eq=np.vstack((A.T,np.ones(len(A)))),
              b_eq=[0]*9+[1],bounds=(0,None),method="highs")
    assert f.success
    ix=np.flatnonzero(f.x>1e-8)
    ns=sp.Matrix(A[ix].T).nullspace()
    assert len(ns)==1
    v=ns[0]
    v=v*sp.ilcm(*[z.q for z in v])
    if v[0]<0: v=-v
    assert min(v)>0
    return list(zip(map(int,ix),map(int,v)))

def cut(R,C,a):
    # R: primitive extreme rays; C: all cuts made so far.
    v=R@a
    p=np.flatnonzero(v>0); m=np.flatnonzero(v<0)
    if not len(m): return R,C
    assert len(p)
    Z=(R@C.T)==0
    facetsets=[int.from_bytes(t.tobytes(),"little") for t in
               np.packbits(Z,axis=1,bitorder="little")]
    raysonside=[int.from_bytes(t.tobytes(),"little") for t in
                np.packbits(Z.T,axis=1,bitorder="little")]
    new=[tuple(map(int,r)) for r in R[v>=0]]
    allmask=(1<<len(R))-1
    for i0 in p:
        i=int(i0)
        for j0 in m:
            j=int(j0)
            h=facetsets[i]&facetsets[j]
            if h.bit_count()<7: continue
            hits=allmask
            while h and hits.bit_count()>2:
                bit=h&-h
                hits &= raysonside[bit.bit_length()-1]
                h-=bit
            if hits.bit_count()!=2: continue
            z=tuple(int(v[i])*int(y)-int(v[j])*int(x) for x,y in zip(R[i],R[j]))
            g=reduce(gcd,z)
            new.append(tuple(x//g for x in z))
    assert len(set(new))==len(new)
    R=np.array(new,dtype=np.int64)
    assert np.abs(R).max()<10**8
    return R,np.vstack((C,a))

def cone(A):
    f=linprog(np.ones(9),A_ub=-A,b_ub=-np.ones(len(A)),bounds=(None,None),method="highs")
    if not f.success:
        cert=infeasible_cert(A)
        assert all(w>0 for _,w in cert) and not sum(w*A[i] for i,w in cert).any()
        return dict(cert=cert)
    u=np.rint(f.x*2000).astype(np.int64)+np.array([2,5,11,3,7,13,17,19,23])
    v=A@u
    if min(v)<=0:
        u=np.rint(f.x*20000).astype(np.int64)
        v=A@u
    assert min(v)>0
    R=C=np.eye(9,dtype=np.int64)
    while True:
        S=A@R.T
        if S.min()>=0: break
        # Ray shooting only chooses cut order; every cut and final membership are exact.
        cand=np.unique(np.argmin(S[:,S.min(axis=0)<0]/v[:,None],axis=0))
        for i in cand:
            R,C=cut(R,C,A[i])
    S=A@R.T
    assert S.min()>=0
    Z=np.packbits(S==0,axis=1,bitorder="little")
    masks=[int.from_bytes(z.tobytes(),"little") for z in Z]
    facets=[]
    for i in sorted(range(len(A)),key=lambda i:-masks[i].bit_count()):
        if not any((masks[i]&masks[j])==masks[i] for j in facets):
            facets.append(i)
    return dict(rays=R,facets=A[facets],interior=u)
'''
(work/"cones.py").write_text(src)
import cones, numpy as np, pickle, time
start=time.monotonic()
for s in k.types:
    a=k.normals(s)
    data=cones.cone(a)
    out=work/("cone"+"".join(map(str,s))+".pkl")
    out.write_bytes(pickle.dumps(data))
    print(s,("positive dependence",data["cert"]) if "cert" in data else
          ("rays",len(data["rays"]),"facets",len(data["facets"]),"max ray entry",data["rays"].max()),
          "sec",round(time.monotonic()-start,1),flush=True)
```
