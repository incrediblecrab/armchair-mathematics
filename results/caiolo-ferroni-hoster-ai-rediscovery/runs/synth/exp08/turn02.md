```python
from pathlib import Path
import sys, time, importlib.util
from collections import Counter
work = Path("/tmp/matroid_f8_9cy_2_zi")
sys.path.insert(0,str(work))
from f8 import *
from ctypes.util import find_library
print("arithmetic backends",[(m,importlib.util.find_spec(m) is not None) for m in ("flint","gmpy2")],
      [(m,find_library(m)) for m in ("gmp","flint")],flush=True)

extra=r'''
from fractions import Fraction
from f8 import *

def halfpoly(h):
    if (len(h)-1)%2:
        q=[h[0]]
        for a in h[1:-1]: q.append(a-q[-1])
        assert q[-1]==h[-1]
        return q
    return h

def sign_at(p,s):
    # Sign of p(-s); s has a power-of-two denominator.
    a,b=s.numerator,s.denominator
    e=b.bit_length()-1
    assert b==1<<e
    v=p[-1]
    for i,c in enumerate(reversed(p[:-1]),1):
        v=(c<<(i*e))-a*v
    return (v>0)-(v<0)

def signs(p,samples):
    out=[]
    for s in samples:
        v=sign_at(p,s)
        if v and (not out or v!=out[-1][1]): out.append((s,v))
    return out

def separator(h):
    p=halfpoly(h); n=(len(p)-1)//2
    for level in (2,4,6,9):
        step=1<<level
        grid=[Fraction(0)]
        # First interval ends before any positive root of p(-s) (Cauchy's bound).
        e=max(1,max(c.bit_length() for c in p)-p[0].bit_length()+3)
        for j in reversed(range(e)):
            grid.extend(Fraction(step+i,step<<(j+1)) for i in range(step))
        grid.append(Fraction(1))
        out=signs(p,grid)
        if len(out)==n+1:
            # Put interior witnesses farther inside the sign intervals.
            import bisect
            inds=[bisect.bisect_left(grid,s) for s,v in out]
            mid=[grid[(i+j-1)//2] for i,j in zip(inds[1:],inds[2:]+[len(grid)])]
            ss=[Fraction(0)]+mid
            if len(signs(p,ss))==n+1: return ss
            return [s for s,v in out]
    raise ArithmeticError("No complete separation on grid")
'''
(work/"f8cert.py").write_text(extra)
from f8cert import *
def decorations(k):
    yield ("empty",),pg(0)
    for h in range(1,k+1):
        for z in range(h):
            yield ("diff",h,z),difference(h,z)
    for a in range(1,k//2+1):
        for b in range(a,k-a+1):
            yield ("split",a,b),disjoint(a,b)
    for t in range(k-8+1):
        for q in range(2):
            yield ("eval",q,t),fiber(seed(q),t,pg(0))

t0=time.monotonic()
for m,k in [(12,4),(5,8),(5,12),(12,12),(13,12),(12,16),(24,12),(36,12)]:
    B=circuit(m)
    base=chow(B,k,pg(0))
    ss=separator(base)
    count=common=0
    for label,D in decorations(k):
        h=chow(B,k,D); p=halfpoly(h); n=(len(p)-1)//2
        if len(signs(p,ss))==n+1: common+=1
        else:
            try: separator(h)
            except ArithmeticError:
                print("GRID INCONCLUSIVE",m,k,label,flush=True)
                print("STURM",sturm(h),"H",h,flush=True)
        count+=1
        if m==12 and k==12 and label in [("eval",0,4),("eval",1,4)]:
            print("matched evaluation label and first 3 gamma coefficients",label,gamma(h)[:3],flush=True)
    print("length, kernel, tested, certified by SAME separator, elapsed",
          m,k,count,common,round(time.monotonic()-t0,2),flush=True)
    if (m,k)==(12,12): print("common sign witnesses in s=-x:",*[str(s) for s in ss],flush=True)
```
