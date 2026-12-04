```python
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod
from hashlib import sha256
from importlib.util import find_spec
from ctypes.util import find_library
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="hl3x4_", dir=".")).resolve()
control = r'''
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod
from hashlib import sha256

@cache
def parts(n, m=4, cap=None):
    if n == 0:
        return ((),)
    if not m:
        return ()
    return tuple((a,)+s for a in range(min(n, n if cap is None else cap),0,-1)
                 for s in parts(n-a,m-1,a))

def dom(a,b):
    return all(sum(a[:i]) >= sum(b[:i]) for i in range(1,len(a)+1))

@cache
def cols(a):
    return tuple(sum(v >= j for v in a) for j in range(1,max(a,default=0)+1))

def digest(entries):
    h = sha256()
    for a,b,v in sorted(entries):
        h.update(f"{a}|{b}|{v}\n".encode("ascii"))
    return h.hexdigest()

def pieri_control(n,k,t=2):
    @cache
    def add(a,r):
        ap=a+(0,)*(4-len(a))
        out=[]
        for I in combinations(range(4),r):
            b=tuple(x+int(i in I) for i,x in enumerate(ap))
            if any(x<y for x,y in zip(b,b[1:])):
                continue
            b=tuple(x for x in b if x)
            affected={b[i] for i in I}
            cells=[(i,j) for i,v in enumerate(a) if i not in I
                   for j in affected if j<=v]
            out.append((b,cells))
        return out

    def box(a,i,j,q):
        arm=a[i]-j
        leg=cols(a)[j-1]-i-1
        return Fraction(1-q**arm*t**(leg+1),1-q**(arm+1)*t**leg)

    @cache
    def elementary(c,q):
        if not c:
            return {():1}
        out={}
        for a,val in elementary(c[:-1],q).items():
            for b,cells in add(a,c[-1]):
                w=prod(box(b,i,j,q)/box(a,i,j,q) for i,j in cells)
                out[b]=out.get(b,0)+val*w
        return out

    q=t**k
    T={}
    result=[]
    for a in sorted(parts(n)):
        mac=elementary(cols(a),q)
        assert mac[a]==1
        row=elementary(cols(a),0).copy()
        for b,v in mac.items():
            if b!=a:
                for u,h in T[b].items():
                    row[u]=row.get(u,0)-v*h
        row={u:h for u,h in row.items() if h}
        T[a]=row
        if len(a)!=3:
            continue
        H=prod((t**(k*(v-j)+cols(a)[j-1]-i)-1)//(t-1)
               for i,v in enumerate(a) for j in range(1,v+1))
        for b in parts(n):
            if len(b)==4 and dom(a,b):
                h=Fraction(H*row.get(b,0))
                assert h.denominator==1
                result.append((a,b,h.numerator))
    return result
'''
(work/"control.py").write_text(control)
exec(control)
print("workspace",work)
print("polynomial backends",
      {p:bool(find_spec(p)) for p in ("flint","gmpy2","numba")},
      {p:find_library(p) for p in ("flint","gmp")})
for k in (2,3,4):
    R=pieri_control(16,k)
    print("independent vertical Pieri: n=16, k=",k,"pairs",len(R),
          "digest at t=2",digest(R),
          "sample (7,5,4)->(5,5,3,3)",
          next(v for a,b,v in R if (a,b)==((7,5,4),(5,5,3,3))))
```
