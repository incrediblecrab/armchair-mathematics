```python
import ctypes.util, importlib.util, shutil, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="lrfaces-"))
src = r'''
from itertools import combinations, combinations_with_replacement, islice
from functools import cache, reduce
from math import gcd

def tableaux(lam, mu, nu):
    n = len(nu)
    lam = tuple(lam) + (0,)*(n-len(lam))
    mu = tuple(mu) + (0,)*(n-len(mu))
    if sum(lam)+sum(mu) != sum(nu) or any(a>b for a,b in zip(lam,nu)):
        return
    def rows(i, used, prev, tab):
        if i == n:
            yield tab
            return
        length = nu[i]-lam[i]
        cap = [mu[k]-used[k] for k in range(i+1)]
        for k in range(1,i+1):
            cap[k] = min(cap[k], used[k-1]-used[k])
        col = [length]*(i+1)
        if i:
            col[0] = lam[i-1]-lam[i]
            for k in range(1,i+1):
                col[k] = col[k-1]+prev[k-1]
        suffix = [0]*(i+2)
        for k in reversed(range(i+1)):
            suffix[k] = suffix[k+1]+cap[k]
        def fill(k, left, row):
            if k == i+1:
                if left == 0:
                    u = tuple(x+y for x,y in zip(used,row)) + used[i+1:]
                    yield from rows(i+1,u,row,tab+(row,))
                return
            lo = max(0,left-suffix[k+1])
            hi = min(left,cap[k],col[k]-(length-left))
            for x in range(lo,hi+1):
                yield from fill(k+1,left-x,row+(x,))
        yield from fill(0,length,())
    yield from rows(0,(0,)*n,(),())

def coeff(l,m,v,cap=None):
    return sum(1 for _ in islice(tableaux(l,m,v),cap))

def part(g):
    return tuple(sum(g[i:]) for i in range(len(g)+1))

def triple(g,n):
    a,b,c = (part(g[i:i+n-1]) for i in range(0,len(g),n-1))
    s = sum(a)+sum(b)+sum(c)
    if s%n: return None
    nu = tuple(s//n-x for x in reversed(c))
    return (a,b,nu) if nu[-1]>=0 else None

@cache
def horn(n):
    H = set()
    for r in range(1,n):
        subs = list(combinations(range(n),r))
        shape = {I:tuple(reversed([x-i for i,x in enumerate(I)])) for I in subs}
        weight = {I:tuple(n*sum(x<j for x in I)-r*j for j in range(1,n)) for I in subs}
        for I in subs:
            for J in subs:
                for K in subs:
                    if coeff(shape[I],shape[J],shape[K],2) != 1: continue
                    Kstar = tuple(n-1-k for k in reversed(K))
                    h = weight[I]+weight[J]+weight[Kstar]
                    d = reduce(gcd,h,0)
                    H.add(tuple(x//d for x in h))
    return tuple(sorted(H))

def reverse(mask,k):
    return sum(((mask>>j)&1)<<(k-1-j) for j in range(k))

def faces(n):
    k=n-1
    for m in combinations_with_replacement(range(1,1<<k),3):
        if m > tuple(sorted(reverse(x,k) for x in m)): continue
        gaps=tuple((a>>j)&1 for a in m for j in range(k))
        penalty=0
        for a in m:
            run=0
            for j in range(k):
                run=0 if a>>j&1 else run+1
                penalty+=run
        yield m,gaps,k*(k-1)//2-penalty

def strict(g,n):
    return all(sum(x*y for x,y in zip(h,g))>0 for h in horn(n))
'''
(work/"lr.py").write_text(src)
exec(src)
from collections import Counter

print("workspace",work)
print("exact solver interfaces",
      {x:bool(importlib.util.find_spec(x)) for x in ("z3","islpy","PyNormaliz","ppl","pysat")},
      {x:ctypes.util.find_library(x) for x in ("isl","z3","normaliz")},
      {x:shutil.which(x) for x in ("Normaliz","normaliz","z3","4ti2-zsolve")})
assert coeff((2,1,0),(2,1,0),(3,2,1)) == 2

for n in (4,5):
    bins=Counter()
    seeds=Counter()
    examples={}
    for masks,g,d in faces(n):
        if d<2: continue
        bins[d]+=1
        t=triple(g,n)
        if not t or not strict(g,n): continue
        h=coeff(*t)
        seeds[d,h]+=1
        examples.setdefault((d,h),(masks,t))
    print("rank",n,"proper Horn normals",len(horn(n)),
          "support orbits by expected dimension",sorted(bins.items()))
    print("all-positive-gaps-one minimal boundary seeds, (dimension,H1):",
          sorted(seeds.items()))
    for key in sorted(examples):
        if key[1]<=4:
            print("seed",key,examples[key])
```
