```python
from pathlib import Path
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import factorial, prod, comb, gcd
import sys
import sympy as sp

paths = sorted(Path.cwd().glob("pinned16_*/orbit16.py"))
print("prior module available:", bool(paths), flush=True)

@lru_cache(None)
def parts(n, cap=16):
    if n == 0:
        return ((),)
    return tuple((j,)+p for j in range(min(n,cap),0,-1) for p in parts(n-j,j))

def cls(p):
    return factorial(16)//prod(t**m*factorial(m) for t,m in Counter(p).items())

def cutjoin(p):
    res = Counter()
    for i,a in enumerate(p):
        r=p[:i]+p[i+1:]
        for h in range(1,a//2+1):
            res[tuple(sorted(r+(h,a-h),reverse=True))] += a if 2*h!=a else a//2
        for j in range(i+1,len(p)):
            b=p[j]
            res[tuple(sorted(p[:i]+p[i+1:j]+p[j+1:]+(a+b,),reverse=True))] += a*b
    return res

P = parts(16)
even=[p for p in P if (16-len(p))%2==0]
odd=[p for p in P if (16-len(p))%2==1]
ie={p:i for i,p in enumerate(even)}
A=sp.zeros(len(even),len(odd))
for j,p in enumerate(odd):
    for t,h in cutjoin(p).items():
        A[ie[t],j]=h
bad=[(tuple(t for t in p if t>1),cls(p)%120) for p in odd if cls(p)%120]
ker=A.nullspace()
print("odd-anchor system:",A.shape,"nullity",len(ker),
      "odd classes failing uniform integrality:",bad,flush=True)
for v in ker:
    scale=sp.ilcm(*(t.q for t in v))
    v=scale*v
    g=sp.igcd(*v)
    v=v/g
    print("primitive odd-anchor kernel support:",
          [(tuple(t for t in p if t>1),int(v[j])) for j,p in enumerate(odd) if v[j]],
          flush=True)
if not bad:
    x=sp.Matrix([cls(p)//120 for p in odd])
    assert A*x==sp.Matrix([cls(p) for p in even])
    print("odd-anchor uniform counts verified",sum(x),flush=True)

# Exact orbit counts and orbit-size distribution by Burnside, with no S16 enumeration.
# For the full H, |H-orbits on S16| is the average of |C_S16(h)|.
# If C_S16(h) has an odd element, its even and odd parts have equal size.
def cen(p):
    return prod(t**m*factorial(m) for t,m in Counter(p).items())

def powtype(a,i):
    g=gcd(a,i)
    return (a//g,)*g

for marked in ((5,),(4,2)):
    k=sum(marked)
    from itertools import product
    oddor=evenor=0
    H=factorial(16-k)*prod(marked)
    for shifts in product(*(range(a) for a in marked)):
        p0=sum((powtype(a,i) for a,i in zip(marked,shifts)),())
        for p in parts(16-k):
            t=p+p0
            wt=factorial(16-k)//cen(p)
            z=cen(t)
            hasodd=any(a%2==0 for a in t) or len(t)>len(set(t))
            oddor+=wt*(z//2 if hasodd else 0)
            evenor+=wt*(z//2 if hasodd else z)
    assert oddor%H==evenor%H==0
    # Supergroup S_k x S_(16-k): conjugation preserves the marked support
    # as a set, and its orbit rows are sums of full H-orbit rows.
    coarse=[0,0]
    for p in parts(k):
        for r in parts(16-k):
            t=p+r
            z=cen(t)
            wt=(factorial(k)//cen(p))*(factorial(16-k)//cen(r))
            hasodd=any(a%2==0 for a in t) or len(t)>len(set(t))
            coarse[0]+=wt*(z//2 if hasodd else z)
            coarse[1]+=wt*(z//2 if hasodd else 0)
    den=factorial(k)*factorial(16-k)
    assert all(v%den==0 for v in coarse)
    print("branch",marked,"full (odd,even)",(oddor//H,evenor//H),
          "set-marked (odd,even)",(coarse[1]//den,coarse[0]//den),flush=True)
```
