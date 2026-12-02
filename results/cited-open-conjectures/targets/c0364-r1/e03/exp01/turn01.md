```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from importlib.util import find_spec
from ctypes.util import find_library
from shutil import which
from math import comb, gcd

print("executables", {x: which(x) for x in ("normaliz","Normaliz","4ti2-zsolve","zsolve","z3","isl","cddexec")})
print("modules", {x: bool(find_spec(x)) for x in ("PyNormaliz","z3","islpy","ppl","cdd","pysat")})
print("libraries", {x: find_library(x) for x in ("normaliz","z3","isl","cddgmp","ppl")})

n = 6
@lru_cache(None)
def lr_small(lam, mu, nu):
    if sum(lam)+sum(mu)!=sum(nu) or any(x>y for x,y in zip(lam,nu)):
        return 0
    cells=[(i,j) for i in range(len(nu)) for j in range(nu[i]-1,lam[i]-1,-1)]
    used=[0]*len(mu)
    tab={}
    def rec(k):
        if k==len(cells):
            return 1
        i,j=cells[k]
        ans=0
        for a in range(tab.get((i-1,j),-1)+1, min(i, tab.get((i,j+1),len(mu)-1))+1):
            if used[a]>=mu[a] or (a and used[a]>=used[a-1]):
                continue
            used[a]+=1
            tab[i,j]=a
            ans+=rec(k+1)
            del tab[i,j]
            used[a]-=1
        return ans
    return rec(0)

horn=[]
for r in range(1,n):
    subs=list(combinations(range(n),r))
    def part(I):
        return tuple(v-i for i,v in reversed(list(enumerate(I))))
    for I in subs:
        for J in subs:
            for K in subs:
                if lr_small(part(I),part(J),part(K))!=1:
                    continue
                W=tuple(n-1-k for k in K)
                horn.append(tuple(n*sum(i<h for i in S)-r*h
                                  for S in (I,J,W) for h in range(1,n)))
print("Horn rows by subset size calculated; total",len(horn))

masks=[S for k in range(1,n) for S in combinations(range(1,n),k)]
def cost(S):
    ends=(0,)+S+(n,)
    return sum(comb(y-x,2) for x,y in zip(ends,ends[1:]))
stats=Counter()
minimal={}
for T in combinations_with_replacement(masks,3):
    d=comb(n-1,2)-sum(map(cost,T))
    if d<2:
        continue
    size=sum(map(len,T))
    stats[d,size]+=1
    minimal[d]=min(minimal.get(d,size),size)
print("wall patterns up to permutation, before testing Horn feasibility:")
for d in sorted(minimal):
    print("nominal d",d,"smallest gap count",minimal[d],"patterns at that count",stats[d,minimal[d]])

def primitive(v):
    g=0
    for x in v: g=gcd(g,x)
    return tuple(x//(g or 1) for x in v)
for d in (2,3):
    examples=[]
    for T in combinations_with_replacement(masks,3):
        if sum(map(len,T))!=minimal[d] or comb(n-1,2)-sum(map(cost,T))!=d:
            continue
        ix=[5*a+h-1 for a,S in enumerate(T) for h in S]
        H={primitive([row[i] for i in ix]) for row in horn}
        if min(map(sum,H))>0:
            examples.append((len(H),T))
    print("all-unit gap point strictly Horn-interior (not yet trace-tested), d",d,
          "patterns",len(examples),"first by projected row count",sorted(examples)[:6])
```
