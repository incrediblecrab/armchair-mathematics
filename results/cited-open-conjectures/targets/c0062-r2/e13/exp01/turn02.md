```python
from pathlib import Path
import sys, time, shutil, importlib.util, ctypes.util
from collections import Counter
import numpy as np
work=Path("/tmp/mac18_ldtizhn1")
sys.path.insert(0,str(work))
import experiment as ex
print("compiler",shutil.which("g++"),"gmp",ctypes.util.find_library("gmp"),
      "flint",importlib.util.find_spec("flint"),"gmpy2",importlib.util.find_spec("gmpy2"),flush=True)

def factor_probe(R,m):
    removed=[]
    for a,b in sorted(((a,b) for a in range(19) for b in range(19) if a+b),key=lambda p:-sum(p)):
        while m and a<R.shape[0] and b<R.shape[1]:
            # Cheap necessary divisibility test at (q,t)=(2^b,2^-a):
            # reduce all monomials along the direction (a,b), including nonprimitive cases.
            c,d=R.shape
            g=R[:c-a,:d-b].copy()
            i,j=a,b
            while i<g.shape[0] and j<g.shape[1]:
                g[i:,j:]+=g[:g.shape[0]-i,:g.shape[1]-j].copy()
                i*=2; j*=2
            h=R.copy()
            h[:c-a,:d-b]-=g
            h[a:,b:]+=g
            if h.any(): break
            removed.append((a,b))
            R=g; m-=1
    return R,m,removed

start=time.monotonic()
for x,y in [((9,6,3),(6,6,3,3)),((10,5,3),(7,4,3,2,1,1)),
            ((6,4,3,2,2,1),(4,3,3,2,2,2,1,1)),((13,4,1),(4,3,3,2,2,2,1,1))]:
    E=ex.E(x,y)
    D=ex.over(E,ex.bfac(y))
    R,m,shift=ex.strip(D,18-len(y))
    F,h,fac=factor_probe(R,m)
    print("probe",x,y,"E-cache",ex.E.cache_info(),"seconds",round(time.monotonic()-start,2),
          "before",R.shape,m,"removed",fac,"after",F.shape,h,
          "status",ex.cert(F,h),flush=True)
cnt,todo=ex.classify(18)
print("survivors by target length",sorted(Counter(len(y) for x,y in todo).items()),flush=True)
```


