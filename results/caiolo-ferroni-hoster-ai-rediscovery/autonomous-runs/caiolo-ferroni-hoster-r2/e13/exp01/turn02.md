```python
from pathlib import Path
import sys, json, time
from collections import Counter

w = Path("chow_freeprod_gsbnwolo").resolve()
sys.path.insert(0,str(w))
(w/"cert.py").write_text(r'''
import json, math
from math import comb
from fractions import Fraction
from pathlib import Path
from functools import cache
import numpy as np
from fp import add

W=Path(__file__).resolve().parent
def tables(q):
    data=json.loads((W/f"tables{q}.json").read_text())
    for k,raw in data.items():
        yield tuple(map(int,k.split(","))),{(i,j):tuple(g) for i,j,*g in raw}

def shift(T,N,M):
    # Vandermonde: coefficient of C(n-N,i) C(m-M,j).
    D=len(next(iter(T.values())))
    U={}
    for (p,z),g in T.items():
        for i in range(max(0,p-N),p+1):
            add(U.setdefault((i,z),[0]*D),g,comb(N,p-i))
    V={}
    for (i,z),g in U.items():
        for j in range(max(0,z-M),z+1):
            add(V.setdefault((i,j),[0]*D),g,comb(M,z-j))
    return {key:tuple(g) for key,g in V.items() if any(g)}

def ev(g,v):
    # Evaluate at t=-v; positive denominator cleared.
    b,c=v.numerator,v.denominator
    a=g[-1]; h=1
    for z in reversed(g[:-1]):
        h*=c; a=z*h-a*b
    return a

@cache
def brackets(g):
    d=len(g)-1
    p=list(g)
    while p and not p[-1]: p.pop()
    if not p or min(p)<0: return None
    scale=max(p)
    rr=np.roots([c/scale for c in reversed(p)])
    if any(abs(z.imag)>1e-7*max(1e-50,abs(z.real)) or z.real>0 for z in rr):
        return None
    return sorted([-float(z.real) for z in rr])+[math.inf]*(d+1-len(p))

def common(V):
    base=V[0,0]
    D=len(base)-1
    if base[0]<=0 or base[-1]<=0 or any(g[0]<0 or g[-1]<0 for g in V.values()):
        return None
    L=[0.]*(D-1); R=[math.inf]*(D-1)
    for g in V.values():
        roots=brackets(g)
        if roots is None: return None
        for j in range(D-1):
            L[j]=max(L[j],roots[j]); R[j]=min(R[j],roots[j+1])
            if L[j]>R[j]*(1+1e-10): return None
    out=[]
    for j,(l,r) in enumerate(zip(L,R),1):
        if l==0 or not math.isfinite(r): return None
        f=Fraction(math.sqrt(l*r))
        ok=False
        for b in (100,10000,10000000,None):
            z=f if b is None else f.limit_denominator(b)
            if z<=0 or (out and z<=out[-1]): continue
            sign=(-1)**j
            if sign*ev(base,z)>0 and all(sign*ev(g,z)>=0 for g in V.values()):
                out.append(z); ok=True; break
        if not ok: return None
    return out
''')
from cert import tables,shift,common,brackets
start=time.monotonic()
miss=[]
for q in (3,5,7,9):
    bad=[]
    for (a,s,h),T in tables(q):
        if common(shift(T,s+1,h+1)) is None:
            bad.append((q,a,s,h))
    print("q",q,"not certified",len(bad),"by rank",dict(sorted(Counter(a+s+h for _,a,s,h in bad).items())),
          "seconds",round(time.monotonic()-start,1),flush=True)
    miss+=bad
    brackets.cache_clear()
(w/"remaining.json").write_text(json.dumps(miss))
print("union of triples", len({tuple(k[1:]) for k in miss}),"first ten",miss[:10], flush=True)
```
