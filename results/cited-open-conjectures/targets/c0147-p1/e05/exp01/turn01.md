```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product
from math import prod
from importlib.util import find_spec
from shutil import which
import ctypes.util

def determinant_terms(L):
    terms = defaultdict(Counter)
    for p in permutations(range(3)):
        sign = (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1,3))
        ds = [L[i]-i+p[i] for i in range(3)]
        for a in product(*(range(d+1) for d in ds)):
            key = tuple(sorted((*a, *(d-x for d,x in zip(ds,a))), reverse=True))
            terms[key][sum(a)] += sign
    return {key:{i:c for i,c in v.items() if c}
            for key,v in terms.items() if any(v.values())}

@cache
def parts(n,h,m):
    if m == 0:
        return [()] if n == 0 else []
    return [(v,)+u for v in range((n+m-1)//m,min(n,h)+1)
            for u in parts(n-v,v,m-1)]

def probe(r,offset):
    n = 3*r
    L = (r+offset,r,r-offset)
    h = L[0]
    terms = determinant_terms(L)
    stages = []
    for m in range(1,7):
        edges = {(key[m-1],key[m:]) for key in terms}
        count = states = 0
        for d,tail in edges:
            for v in parts(n-sum(tail),h,m):
                if v[-1] > d or d > v[0]:
                    continue
                states += 1
                # Coefficient counts interlacing predecessors of size |v|-d.
                # Subtracting each v[i+1] leaves a box product of geometric sums.
                target = v[0]-d
                f = [1]+[0]*target
                for a,b in zip(v,v[1:]):
                    g=[]; z=0
                    for j in range(target+1):
                        z += f[j]
                        if j>a-b: z -= f[j-(a-b)-1]
                        g.append(z)
                    f=g
                count += f[target]
        stages.append(count)
    # Exact diagonal certificate directly from (1.1) and monic triangularity.
    factors = [sum(b>=i for b in L[j+1:])+2*(L[j]-i+1)
               for j in range(3) for i in range(1,L[j]+1)]
    poly = [1]
    for f in factors:
        out=[0]*(len(poly)+f-1)
        for i,c in enumerate(poly):
            for j in range(f): out[i+j]+=c
        poly=out
    assert poly==poly[::-1] and min(poly)==1
    print("r,offset",r,offset,"combined products",len(terms),
          "strip transitions by stage (upper bounds)",stages,
          "diagonal degree, midpoint coefficient",len(poly)-1,poly[(len(poly)-1)//2],
          flush=True)

print("available", {k:bool(find_spec(k)) for k in ("flint","gmpy2","numba","Cython")},
      {k:which(k) for k in ("g++","clang++")},
      {k:ctypes.util.find_library(k) for k in ("gmp","gmpxx","flint")},flush=True)
for r in (6,9,12):
    for offset in (0,1):
        probe(r,offset)
```
