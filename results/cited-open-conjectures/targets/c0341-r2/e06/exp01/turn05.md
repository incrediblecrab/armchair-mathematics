```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter

# Same face-insertion hypothesis at k=3 and 4. Tight pair type d means walks
# of lengths 2d and 2k+3-2d. In KG(2k+1,k), two even steps can exchange
# one element; an odd path can end with one disjointness step. Thus for
# endpoint exchange distance j the exact pair condition is d-1 <= j <= d.
def triangle_strategy(k):
    q = 2*k+1
    D = range(1,k+2)
    E = tuple(combinations(range(3),2))
    F = tuple(combinations(range(4),3))
    def metric(t):
        return 2*max(t) <= sum(t) <= q+2
    tri = {t for t in product(D,repeat=3) if metric(t)}
    # An orbit is the ordered histogram of palette-element membership masks.
    H = [(q,)]
    for n in range(4):
        J = []
        for h in H:
            for tail in product(*(range(v+1) for v in h[1:])):
                x = (k-sum(tail),)+tail
                if 0 <= x[0] <= h[0]:
                    J.append(tuple(a-b for a,b in zip(h,x))+x)
        H = J
        if n == 2:
            R = H
    Q = H
    ix = {r:i for i,r in enumerate(R)}
    def restrict(h,f):
        g = [0]*8
        for s,v in enumerate(h):
            g[sum(((s>>a)&1)<<i for i,a in enumerate(f))] += v
        return tuple(g)
    L = [[0]*len(R) for f in F]
    for j,h in enumerate(Q):
        for f,row in zip(F,L):
            row[ix[restrict(h,f)]] |= 1<<j
    dist = [tuple(k-sum(v for s,v in enumerate(r) if s>>a&1 and s>>b&1)
                  for a,b in E) for r in R]
    T = {t:sum(1<<j for j,z in enumerate(dist)
               if all(d-1 <= a <= d for a,d in zip(z,t))) for t in tri}
    four = [((a,b,d),(a,c,e),(b,c,f),(d,e,f))
            for a,b,c,d,e,f in product(D,repeat=6)
            if {(a,b,d),(a,c,e),(b,c,f),(d,e,f)} <= tri]
    print("k, triangle/tetrahedron metrics, triple/quadruple palette orbits:",
          k,len(tri),len(four),len(R),len(Q),flush=True)
    full = (1<<len(Q))-1
    while True:
        U = T.copy()
        Z = [{t:sum(v for j,v in enumerate(row) if m>>j&1) for t,m in T.items()}
             for row in L]
        @lru_cache(12000)
        def project(i,m):
            return sum(1<<j for j,v in enumerate(L[i]) if v&m)
        for t in four:
            m = Z[0][t[0]] & Z[1][t[1]] & Z[2][t[2]] & Z[3][t[3]]
            for i,u in enumerate(t):
                U[u] &= project(i,m)
        deleted = sum((T[t]^U[t]).bit_count() for t in tri)
        print("deleted",deleted,"sizes",sorted(Counter(m.bit_count() for m in U.values()).items()),
              flush=True)
        project.cache_clear()
        if U==T or not all(U.values()):
            return
        T = U

for k in (3,4):
    triangle_strategy(k)
```
