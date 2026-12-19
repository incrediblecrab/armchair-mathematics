```python
from pathlib import Path
import sys, shutil, importlib.util, ctypes.util, time, itertools
import numpy as np
from collections import Counter
if "work" not in globals():
    work=next(Path(".").glob("lr_unit_5kf7_40e")).resolve()
sys.path.insert(0,str(work))
from unit import *
print("exact polyhedral tools",[(s,shutil.which(s)) for s in ("Normaliz","normaliz","z3","isl_polyhedron_sample","c++")],
      [(s,ctypes.util.find_library(s)) for s in ("isl","z3","normaliz")],
      [(s,importlib.util.find_spec(s) is not None) for s in ("islpy","z3","PyNormaliz","pysat")],flush=True)

# For fixed delta, splitting off a paired column leaves delta unchanged.
# A terminal box can be compressed to min(g_i,d_i) for counting. For
# feasibility of strictness lift saturated coordinates to U: Horn normals
# are nonnegative in g, and its deficit offset is >= -sum(d).
s=r'''
import numpy as np
from itertools import product
from functools import lru_cache
from collections import Counter
from unit import *
def maxbad(d,mode="both"):
    # Coordinatewise maximal boxes in which fewer than four flows fit.
    X=np.stack(list(flows(d))); V=demands(X)
    assert np.all(V<=np.tile(d,2))
    def bits(t): return int.from_bytes(np.packbits(t,bitorder="little").tobytes(),"little")
    lim=tuple(d)*2
    if mode=="plateau": lim=tuple(0 if i in (0,7) else v for i,v in enumerate(lim))
    if mode=="one": lim=tuple(0 if i==0 else v for i,v in enumerate(lim))
    masks=[[bits(V[:,i]<=k) for k in range(t+1)] for i,t in enumerate(lim)]
    # For each inner gap vector a, find the maximal bad b's by a monotone
    # staircase search. If a has a bad upward neighbor, discard the pair.
    def side(lims,ms):
        for v in product(*(range(t+1) for t in lims)):
            h=(1<<len(V))-1
            for m,k in zip(ms,v): h &= m[k]
            yield v,h
    A=dict(side(lim[:7],masks[:7]))
    B=dict(side(lim[7:],masks[7:]))
    def up(v,l):
        return [v[:i]+(k+1,)+v[i+1:] for i,k in enumerate(v) if k<l[i]]
    # Pack the entire b grid into one integer. A row is bad iff it has
    # fewer than four supporting tableau profiles, counting multiplicity.
    bs=list(B); shape=tuple(i+1 for i in lim[7:])
    bval=np.array(bs,dtype=np.int16)
    full=(1<<len(bs))-1
    step=[int(np.prod(shape[i+1:],dtype=int)) for i in range(7)]
    can=[bits(bval[:,i]<lim[i+7]) for i in range(7)]
    blist=list(B.values())
    def badmask(h):
        return bits(np.fromiter(((h&b).bit_count()<4 for b in blist),dtype=bool,count=len(blist)))
    bad={}; records=[]
    for a,h in reversed(list(A.items())):
        bad[a]=z=badmask(h)
        m=z
        for i,k in enumerate(step):
            if can[i]: m &= ~((z>>k)&can[i])
        for a1 in up(a,lim[:7]): m &= ~bad[a1]
        while m:
            low=m&-m; idx=low.bit_length()-1; m-=low
            records.append((a+bs[idx],(h&blist[idx]).bit_count()))
    return X,V,records

def assess(d,mode):
    D,K,r,H=horns()
    dd=np.diff((0,)+tuple(d)+(0,)).astype(np.int32)
    off=K@dd
    U=max(6,1+sum(d),1+2*max(d))
    X,V,recs=maxbad(d,mode)
    flags=Counter(); survivors=[]
    for g,c in recs:
        # Fixed zero coordinates (leading plateaus) are not lifted.
        G=tuple(U if v==d[i%7] else v for i,v in enumerate(g))
        L,M,N=boundary(d,G)
        nc=[v-w for v,w in zip(N,N[1:])]
        if min(nc)<0: flags["nonpartition"]+=1; continue
        costs=(sidecost(G[:7]),sidecost(G[7:]),sidecost(nc))
        if max(costs)>9 or sum(costs)>13: flags["cost"]+=1; continue
        if min(L[0],M[0])<5: flags["width"]+=1; continue
        sl=D@np.array(G,dtype=np.int32)+off
        if min(sl)<1: flags["Horn"]+=1; continue
        flags["residual"]+=1
        survivors.append((G,c,costs,int(min(sl))))
    return len(V),len(recs),dict(flags),survivors
'''
(work/"boxes.py").write_text(s)
from boxes import assess
for d,mode in [((1,2,2,4,2,2,1),"both"),((1,2,2,2,2,4,1),"both"),
               ((1,2,2,2,2,2,4),"plateau")]:
    t=time.monotonic()
    n,b,f,ex=assess(d,mode)
    print(d,mode,"flows",n,"maximal bad boxes",b,"exclusions",f,"first",ex[:1],
          "seconds",round(time.monotonic()-t,2),flush=True)
```
