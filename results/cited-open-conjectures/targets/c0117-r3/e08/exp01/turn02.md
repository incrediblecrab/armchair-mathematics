```python
from sympy.polys.rings import ring
from sympy import ZZ
from time import monotonic
from pathlib import Path
import subprocess

# Strip a^k from D_k, with a=I_0(2z), y=I_1(2z)/a, t=1/z.
R,t,y = ring("t,y", ZZ)
def deriv(p,k):
    return -t*t*p.diff(t) + (2-2*y*y-t*y)*p.diff(y) + 2*k*y*p

prev, p = R.one, R.one
start = monotonic()
polys = {1:p}
for k in range(1,20):
    q = deriv(p,k)
    num = p*(deriv(q,k)+t*q)-q*q
    nxt = num.exquo(4*prev)
    prev,p = p,nxt
    polys[k+1] = p
    print(k+1,len(p),p.degree(t),p.degree(y),round(monotonic()-start,2),flush=True)

# Portable text cache; each record is k, power of 1/z, power of y, coefficient.
f = Path("lis20_gessel_terms.txt")
with f.open("w") as out:
    for k,p in polys.items():
        for (h,j),c in sorted(p.items()):
            assert (h-j)%2 == 0 and j<=k
            print(k,h,j,c,file=out)
print("cache",f.stat().st_size,"bytes")
print("GMP development files:",subprocess.run(
    ["g++","-x","c++","-fsyntax-only","-"],input="#include <gmpxx.h>\n",
    text=True,capture_output=True).returncode)
```
