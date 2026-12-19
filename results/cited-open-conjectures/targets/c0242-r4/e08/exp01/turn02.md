```python
from pathlib import Path
import runpy, shutil, importlib.util, ctypes.util
from time import monotonic
p = Path("endpoint_hnf_y3kof__x.py")
assert p.is_file()
D = runpy.run_path(str(p))
print("Available arithmetic backends:", {x:bool(importlib.util.find_spec(x)) for x in ("gmpy2","flint","numba","Cython")}, "compiler",shutil.which("g++"),"gmp",ctypes.util.find_library("gmp"),flush=True)
start=monotonic()
peak=(0,0)
slow=[]
joins=0
last=730
try:
    for n in range(731,1501):
        tic=monotonic()
        hits,m,j=D["search"](n,start+246)
        last=n
        joins+=j
        peak=max(peak,(m,n))
        slow=sorted(slow+[(round(monotonic()-tic,3),n,m)],reverse=True)[:8]
        if hits:
            print("COUNTEREXAMPLE:",n,hits[0],flush=True)
            break
        if n%25==0 or monotonic()-tic>5:
            print("complete",n,"peak",peak,"last seconds",round(monotonic()-tic,2),"elapsed",round(monotonic()-start,2),flush=True)
except D["Limit"] as e:
    print("INCOMPLETE:",e,flush=True)
print("Last complete",last,"joins since 730",joins,"slowest (seconds,n,states)",slow,flush=True)
```
