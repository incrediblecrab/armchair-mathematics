```python
from pathlib import Path
w = Path("/tmp/overlap_a6_svxvomgy")
src = r'''
from moments import *
from itertools import permutations
import numpy as np
from time import monotonic

# Generate columns on A7 and then restrict them to the requested union.
# Averaging over right translations and simultaneous relabelings makes
# every unconditioned triple probability constant on its rerooted orbit.
def tables():
    _, vs = pickle.loads((W/'coverage.pkl').read_bytes())
    S=np.array(list(permutations(range(7))),dtype=np.uint8)
    E=S[(sum((S[:,i]>S[:,j]).astype(int) for i,j in combinations(range(7),2))%2)==0]
    powers=7**np.arange(7,dtype=np.int32)
    idx=np.full(7**7,-1,dtype=np.int16)
    idx[E@powers]=np.arange(len(E))
    ei=np.argsort(E,axis=1)
    rel=np.empty((len(E),len(E)),np.int16)
    conj=np.empty((len(E),len(S)),np.int16)
    si=np.argsort(S,axis=1)
    for i,e in enumerate(E):
        rel[i]=idx[ei[i][E]@powers]  # entry i,j = E[j] E[i]^-1
        conj[i]=idx[np.take_along_axis(S,e[si],axis=1)@powers]
    assert rel.min()==conj.min()==0 and np.all(rel.diagonal()==0)
    ts=sorted(set(typ(bytes(e)) for e in E))
    ty=np.array([ts.index(typ(bytes(e))) for e in E],dtype=np.int16)
    bad=np.isin(ty,[ts.index(t) for t in ((),(3,),(2,2))])
    ok=~bad[rel]
    # -2 = not yet classified; -1 = incompatible/repeated
    orb=np.full(rel.shape,-2,dtype=np.int16)
    orb[~ok | bad[:,None] | bad[None,:]]=-1
    keys=[]; ids={}
    for i in range(len(E)):
        for j in np.flatnonzero(orb[i]==-2):
            if orb[i,j]!=-2: continue
            k=fold(key(bytes(E[i])+I[7:],bytes(E[j])+I[7:]))
            if k not in ids: ids[k]=len(keys); keys.append(k)
            orb[conj[i],conj[j]]=ids[k]
    assert orb.min()==-1 and np.array_equal(orb,orb.T)
    mult=np.bincount(orb[orb>=0],minlength=len(keys))
    hits=[k for k in keys if ('t',k) in vs]
    union=np.flatnonzero((E[:,5]==5)|(E[:,6]==6))
    assert len(union)==660 and len(E)==2520
    np.savez(W/'tables.npz',E=E,rel=rel,ty=ty,ok=ok,orb=orb,mult=mult,union=union)
    (W/'keys.pkl').write_bytes(pickle.dumps((ts,keys)))
    print("A7 pair types and rooted counts",list(zip(ts,np.bincount(ty).tolist())))
    print("A7 compatible triple orbits",len(keys),"linked to coverage",len(hits),
          "unordered triples",int(mult.sum())*2520//6,
          "min/max rooted multiplicity",int(mult.min()),int(mult.max()))
    print("union vertices",len(union),"union conflict edges",
          (int((~ok[np.ix_(union,union)]).sum())-660)//2,flush=True)

if __name__=='__main__': tables()
'''
(w/"local.py").write_text(src)
import sys, runpy
sys.path.insert(0,str(w))
runpy.run_path(str(w/"local.py"),run_name="__main__")
```
