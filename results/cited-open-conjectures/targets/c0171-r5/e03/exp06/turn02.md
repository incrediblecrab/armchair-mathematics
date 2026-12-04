```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import isqrt

# Exhaust all BFS-layer profiles with n-1-e <= 3, for the long, odd arm.
# A run of >=3 singleton layers has a bridge incident to an internal
# degree-2 vertex. Subdividing it adds 1/2 to R and 1 to e, so the long
# odd gap is unchanged. Three singleton layers per run therefore suffice.
Q = 1 << 72
W = [0] + [isqrt(Q*Q//p) for p in range(1, 257)]
best, totals = {}, Counter()

def compositions(k):
    if not k:
        yield ()
    for i in range(1, k+1):
        for rest in compositions(k-i):
            yield (i,) + rest

@lru_cache(None)
def internal(V):
    E = tuple(combinations(V, 2))
    return tuple(tuple(E[i] for i in range(len(E)) if m >> i & 1)
                 for m in range(1 << len(E)))

@lru_cache(None)
def crossing(U, V):
    # Every vertex of the next BFS layer must have a predecessor.
    nb = [tuple(u for i,u in enumerate(U) if mask >> i & 1)
          for mask in range(1, 1 << len(U))]
    return tuple(tuple((u,v) for v,S in zip(V,rows) for u in S)
                 for rows in product(nb, repeat=len(V)))

def coeff(H, e):
    C = Counter({1: -Fraction(e+3, 2)})
    for p,m in H.items():
        h = max(i for i in range(1,isqrt(p)+1) if p%(i*i)==0)
        s = p//(h*h)
        C[s] += Fraction(m,h*s)
    return {s:v for s,v in C.items() if v}

def check(width, k):
    n, e = sum(width), len(width)-1
    layers, t = [], 0
    for b in width:
        layers.append(tuple(range(t,t+b)))
        t += b
    opts = [internal(V) for V in layers if len(V)>1]
    opts += [crossing(U,V) for U,V in zip(layers,layers[1:])]
    if sum(max(map(len,T)) for T in opts) < n+4:
        return
    fixed = tuple(edge for T in opts if len(T)==1 for edge in T[0])
    opts = [T for T in opts if len(T)>1]
    for parts in product(*opts):
        m = len(fixed) + sum(map(len,parts))
        c = m-n+1
        if c<5:
            continue
        E = fixed + sum(parts,())
        D = [0]*n
        D[0] = 1  # degree correction for the incoming arm
        for u,v in E:
            D[u] += 1
            D[v] += 1
        P = [D[u]*D[v] for u,v in E] + [2*D[0], 2]
        lo = sum(W[p] for p in P) - (e+3)*(Q//2)
        assert lo > 0, (width,E,P,lo)
        tag = (k,c)
        totals[tag] += 1
        if tag in best:
            blo, bn, H0, e0, *_ = best[tag]
            if lo >= blo+bn:
                continue
            if lo+len(P) > blo:
                assert coeff(Counter(P),e) == coeff(H0,e0), (width,E)
                continue
        best[tag] = (lo,len(P),Counter(P),e,width,E)

for k in range(1,4):
    for parts in compositions(k):
        for runs in product(range(4), repeat=len(parts)+1):
            if runs[0]==0:
                continue
            width = (1,)*runs[0]
            for i,b in enumerate(parts):
                width += (b+1,) + (1,)*runs[i+1]
            check(width,k)
for tag in sorted(best):
    lo,n,H,e,width,E = best[tag]
    print("surplus,rank",tag,"labelled representatives",totals[tag],
          "min gap {s: coefficient of sqrt(s)}",coeff(H,e))
    print(" layers",width,"root 0, edges",sorted(E))
```
