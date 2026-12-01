```python
from pathlib import Path
import tempfile, sys, time, importlib.util, shutil, ctypes.util
from collections import Counter
work = Path(tempfile.gettempdir()) / "f12_b1zw895n"
sys.path.insert(0,str(work))
import engine as e
print("Arithmetic:", {n:bool(importlib.util.find_spec(n)) for n in ("gmpy2","flint","sympy")},
      "gmp:",ctypes.util.find_library("gmp"),"C++ compiler:",shutil.which("c++"),
      "GMP headers:",[str(p) for p in (Path("/usr/include/gmp.h"),Path("/usr/include/x86_64-linux-gnu/gmp.h")) if p.exists()],flush=True)
cs={e.start}; todo=list(cs)
while todo:
    for q,*_ in e.kernel(todo.pop()):
        if q not in cs: cs.add(q);todo.append(q)
cs=sorted(cs,key=lambda q:(q[0],-len(q[-1]),q))
def stats(q):
    d=e.kernel(q)
    return (len(d),len({k[0] for k in d}),[(k[1:],v) for k,v in d.items() if k[0]==q])
for i,q in enumerate(cs): print("core",i,q,stats(q),flush=True)
def const(a,b,c):
    # Properly color the named K2,2 first. Its two sides use i,j distinct
    # colors respectively, necessarily disjoint, with i,j in {1,2}.
    # The linear chromatic coefficient gives the signed Mobius number.
    return (-1)**(3+a+b+c)*sum((-1)**(i+j-1)*e.factorial(i+j-1)*(-i)**a*(-j)**b*
                                  (-1)**c*e.factorial(i+j+c-1)//e.factorial(i+j-1)
                                  for i in (1,2) for j in (1,2))
for a,b,c in [(2,68,1),(3,67,1),(2,67,2),(1,5,65)]:
    now=time.monotonic()
    h=e.coeff(a,b,c)
    assert h[0]==const(a,b,c)
    n,br=e.certify(h)
    (work/f'h_{a}_{b}_{c}.txt').write_text(repr(h))
    print("split", (a,b,c),"constant",h[0],"certified pairs",n,"seconds",round(time.monotonic()-now,2),flush=True)
```

