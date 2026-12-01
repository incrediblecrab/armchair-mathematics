```python
import itertools, math, time
from functools import lru_cache
from fractions import Fraction
import numpy as np

start=time.monotonic()

@lru_cache(None)
def prep(r):
    masks=[s for s in range(1<<(r-2)) if not (s&(s<<1))]
    idx={s:i for i,s in enumerate(masks)}
    seg=[]
    for s in masks:
        cut=[0]+[j+1 for j in range(r-2) if s>>j&1]+[r]
        seg.append([i*r+j-1 for i,j in zip(cut,cut[1:])])
    diff=[(i,idx[s^(1<<j)]) for j in range(r-2) for i,s in enumerate(masks) if s>>j&1]
    return seg,diff,[s.bit_count() for s in masks]

def gamma(a):
    r=len(a);seg,diff,size=prep(r);fac=math.factorial(sum(a))
    den=[0]*(r*r)
    for i in range(r):
        total=0;d=1
        for j in range(i,r):
            total+=a[j];d*=total
            den[i*r+j]=d
    h=[fac//math.prod(den[i] for i in v) for v in seg]
    for i,j in diff:h[i]-=h[j]
    g=[0]*((r-1)//2+1)
    for v,k in zip(h,size):g[k]+=v
    return tuple(g)

def comps(n,r):
    for cuts in itertools.combinations(range(1,n-1),r-2):
        t=(0,)+cuts+(n-1,)
        yield (1,)+tuple(y-x for x,y in zip(t,t[1:]))

gs={};gaps={}
def extend(n,r):
    G=gs.setdefault(r,[])
    for a in comps(n,r):
        g=gamma(a);assert min(g)>0
        G.append(g)
        if r in gaps and gaps[r] is None:continue
        z=np.roots(g[::-1])
        if max(abs(z.imag))>1.e-7 or max(z.real)>=0:
            gaps[r]=None;continue
        t=sorted(-z.real)
        if r not in gaps:gaps[r]=list(zip(t,t[1:]))
        else:
            gaps[r]=[(max(l,x),min(u,y)) for (l,u),x,y in zip(gaps[r],t,t[1:])]
            if any(l>=u for l,u in gaps[r]):gaps[r]=None

def certify(r):
    if gaps[r] is None:return None
    pts=[]
    for j,(l,u) in enumerate(gaps[r],1):
        for d in range(1,4097):
            p=math.floor(l*d)+1
            if p/d>=u:continue
            if all((-1)**j*sum(c*(-p)**k*d**(len(g)-1-k) for k,c in enumerate(g))>0 for g in gs[r]):
                pts.append(str(Fraction(p,d)));break
        else:return None
    return pts

last={};bestall=None
for n in range(5,19):
    for r in range(5,n+1):
        extend(n,r)
    cert={r:certify(r) for r in range(5,n+1)}
    for r,pts in cert.items():
        if pts is not None:last[r]=(n,pts)
    if all(v is not None for v in cert.values()):bestall=n,cert
    print(n,"uncertified ranks",[k for k,v in cert.items() if v is None], "time",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>110:break
print("Largest full range:",bestall,flush=True)
for r in (5,6,7,8):
    n=max(n0 for n0 in [len_a for len_a in range(5,n+1)]) if False else None
    old=last[r][0]
    if gaps[r] is None:continue
    for newn in range(old+1,36):
        if time.monotonic()-start>220:break
        extend(newn,r);pts=certify(r)
        if pts is None:break
        last[r]=(newn,pts)
print("individual ranges",last,flush=True)
```
