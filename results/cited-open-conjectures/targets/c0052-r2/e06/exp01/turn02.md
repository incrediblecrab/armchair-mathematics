```python
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(next(Path(".").glob("schett19_*.py")))).items() if not k.startswith("__")})
from math import gcd

V=matrix(36,19).T@endpoint_matrix()
def vector(parts):
    p=0
    a=np.array([1],dtype=object)
    for r in parts:
        a=matrix(p,r)@a
        p+=r
    return a
def certify_miss(parts):
    import sympy as sp
    t=sp.symbols("t")
    g=matrix(36,19)@vector(parts)
    gamma=[int(g[index(55)[15,j]]) for j in range(7)]
    P=sp.Poly(sum(c*t**j*(1+t)**(12-2*j) for j,c in enumerate(gamma)),t)
    sf=P.sqf_part()
    chain=sf.sturm()
    signs=[[int(sp.sign(f.LC()))*d**f.degree() for f in chain] for d in (-1,1)]
    var=[sum(a!=b for a,b in zip(s,s[1:])) for s in signs]
    print("MISS prefix",parts,"gamma",gamma,"row increasing",P.all_coeffs()[::-1],
          "sf degree",sf.degree(),"Sturm variations",var,flush=True)
for parts in ((36,), (1,)*36, (2,)*18,(3,)*12,(4,)*9,(6,)*6,
              (1,2,3,4,5,6,7,8),(8,7,6,5,4,3,2,1)):
    e=vector(parts)@V
    print("actual",parts if len(parts)<10 else (parts[0],"repeated",len(parts)),
          tuple(map(int,np.sign(e))),flush=True)
    if min(e)<=0: certify_miss(parts)

# Normalize by F(1,1,1), whose block multiplier is independent of the tree.
# Componentwise integer intervals, rounded outward on a fixed binary grid.
D=1<<240
L=[np.array([D],dtype=object)]
U=[L[0].copy()]
def multiplier(p,r):
    return comb(p+2*r,r)*(p+1)//(p+r+1)
for q in range(1,37):
    lo=hi=None
    for p in range(q):
        r=q-p
        T=matrix(p,r)
        m=multiplier(p,r)
        a=(T@L[p])//m
        b=-((-T@U[p])//m)
        if lo is None: lo,hi=a,b
        else: lo,hi=np.minimum(a,lo),np.maximum(b,hi)
    L.append(lo); U.append(hi)
def lower(p,W):
    return L[p]@np.maximum(W,0)+U[p]@np.minimum(W,0)
print("envelope passes at size 36",tuple(map(bool,lower(36,V)>0)))
cnt=Counter()
for r in range(1,37):
    p=36-r
    W=matrix(p,r).T@V
    rem=tuple(map(int,np.flatnonzero(lower(p,W)<=0)))
    cnt[rem]+=compositions(p)
    print("envelope last",r,"unresolved",rem)
print("one-level envelope profile counts",dict(cnt),flush=True)
```
