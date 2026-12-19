```python
from itertools import product, combinations
from collections import Counter
from functools import lru_cache
from math import isqrt
import sympy as S

# C, explicit first and penultimate layers, terminal T.
# In the middle, each run of ordinary width-two layers is represented
# by 0,1,2,3 layers; 3 stands for any length >=3.
def words(k):
    for r in range(1, 2 * k + 10):
        for sites in __import__("itertools").combinations_with_replacement(range(1, r+1), k):
            a = [1] + [2]*(r-1) + [1]
            for i in sites:
                a[i] += 1
            run = 0
            for w in a[2:r-1]:
                run = run+1 if w == 2 else 0
                if run > 3:
                    break
            else:
                yield tuple(a)

@lru_cache(None)
def links(p, q, first, terminal):
    if first:
        return (tuple((0,j) for j in range(q)),)
    if p == q == 2 and not terminal:
        return (((0,0),(1,1)),)  # independently relabel along each matching run
    out = []
    for cols in product(range(1,1<<p), repeat=q):
        if not terminal and __import__("functools").reduce(int.__and__, cols):
            continue  # a common parent would give a common first step
        out.append(tuple((i,j) for j,b in enumerate(cols) for i in range(p) if b>>i&1))
    return tuple(out)

def edge_options(a):
    r = len(a)-1
    base = [0]
    for w in a:
        base.append(base[-1]+w)
    for i in range(1,r+1):
        yield [tuple((base[i-1]+u,base[i]+v) for u,v in es)
               for es in links(a[i-1],a[i],i==1,i==r)]
        if a[i] == 2 and 2 <= i <= r-2:
            continue
        for u,v in combinations(range(base[i],base[i+1]),2):
            yield ((), ((u,v),))

P = 10**15
@lru_cache(None)
def unit(d,e):
    return isqrt(P*P//(d*e))

def energy(n,h):
    return S.expand(n-2*sum(m/S.sqrt(d*e) for (d,e),m in h.items()))

for k in (0,1):
    stats = Counter()
    best = None
    for a in words(k):
        n = sum(a)
        stats["width words"] += 1
        for parts in product(*edge_options(a)):
            edges = sum(parts,())
            deg = [0]*n
            for u,v in edges:
                deg[u] += 1
                deg[v] += 1
            # A spanning tree extending a maximum-degree star has >=Delta leaves,
            # hence any realization at the claimed radius must have Delta<=k+2.
            if max(deg)>k+2:
                continue
            stats["degree-admissible labeled templates"] += 1
            h = Counter(tuple(sorted((deg[u],deg[v]))) for u,v in edges)
            up = n*P-2*sum(m*unit(d,e) for (d,e),m in h.items())
            lo = up-2*len(edges)
            if lo>k*P or (up>k*P and energy(n,h)>k):
                stats["Q>k"] += 1
                if deg.count(1)==2 and max(deg)<=2:
                    stats["of which paths"] += 1
                else:
                    print("SURVIVOR",k,a,edges,energy(n,h),flush=True)
            if best is None or lo>best[1] or (
                up>=best[0] and energy(n,h)>energy(best[2],best[3])
            ):
                best=(lo,up,n,h,a,edges)
    print("k",k,dict(stats),"max Q",energy(best[2],best[3]),
          "attaining widths",best[4],"edges",best[5],flush=True)
```
