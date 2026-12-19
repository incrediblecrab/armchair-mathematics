```python
from functools import cache
from itertools import product, accumulate
from importlib.util import find_spec
from ctypes.util import find_library
import shutil

print("arithmetic:", {p:bool(find_spec(p)) for p in ("gmpy2","flint","numba","Cython")})
print("native:", {p:find_library(p) for p in ("gmp","gmpxx","flint","ntl")}, "compiler:",shutil.which("g++"))

@cache
def cols(n,w,cap=100):
    if not w:
        return [()] if n==0 else []
    return [(v,)+tail for v in range(min(n,cap),-1,-1)
            for tail in cols(n-v,w-1,v)]
def above(b,a):
    return all(x>=y for x,y in zip(accumulate(b),accumulate(a)))
def outer(x,r):
    for ds in product(*(range(v-u+1) for v,u in zip(x,x[1:]))):
        d=r-sum(ds)
        if d>=0:
            yield tuple(v+h for v,h in zip(x,(d,)+ds))
def pred(a):
    w=sum(v>0 for v in a)
    return a[:w-1]+(0,)*(5-w),a[w-1]

for n in (32,36):
    A=cols(n,4)
    S=[a for a in A if a[0]>a[1]>a[2]>a[3]>0]
    T=[b for b in A if b[3]==0 and b[2]>=2 and b[1]-b[2]>=2 and b[0]-b[1]>=6]
    pairs=[(a,b) for a in S for b in T if above(b,a)]
    needed=set(S)
    edges=0
    for a in reversed(A):
        if a not in needed: continue
        x,r=pred(a)
        ys=list(outer(x,r))
        assert a in ys and all(above(y,a) for y in ys)
        needed.update(ys)
        edges+=len(ys)-1
    print("n, all shapes, sources, targets, pairs, same-size dependencies, offdiag edges:",
          n,len(A),len(S),len(T),len(pairs),len(needed),edges)
    for k in (2,3):
        deg=lambda a,b: k*sum(i*v for i,v in enumerate(a))+sum(v*(v-1)//2 for v in b)
        print("k, degree range, sample (source columns,target columns,D):",k,
              (min(deg(a,b) for a,b in pairs),max(deg(a,b) for a,b in pairs)),
              max(((a,b,deg(a,b)) for a,b in pairs),key=lambda p:p[2]))
```
