```python
from itertools import combinations, permutations
from math import comb, prod
from collections import Counter
import numpy as np

tri = [(0,1,2), (0,1,3), (0,2,4), (1,2,5)]
edges = sorted({e for T in tri for e in combinations(T, 2)})
autos = [g for g in permutations(range(6))
         if {tuple(sorted(g[i] for i in T)) for T in tri} == set(tri)]
seed = ((0,3), (2,4))
pairs = list(permutations(edges, 2))
reps, seen = [], set()
for E, F in [seed] + pairs:
    if (E,F) not in seen:
        reps.append((E,F))
        seen.update((tuple(sorted(g[i] for i in E)), tuple(sorted(g[i] for i in F)))
                    for g in autos)
assert seen == set(pairs)
print("ordered pairs, automorphisms, orbits:", len(pairs), len(autos), len(reps))

def joint(k, E, F):
    # H[u,v] counts base labels with x_E=u and x_F=v.
    assert (k+1)**6 < 2**63
    H = np.zeros((k+1,k+1), dtype=np.int64)
    e, f = E[1], F[1]
    unused = [j for j in (3,4,5) if j not in (e,f)]
    steps = np.arange(k+1)
    for a in range(k+1):
        for b in range(k-a+1):
            for c in range(k-a-b+1):
                x = (a,b,c,0,0,0)
                n = (1,1,1,k+1-a-b,k+1-a-c,k+1-b-c)
                u, v = x[E[0]] + x[e], x[F[0]] + x[f]
                w = prod(n[j] for j in unused)
                if e == f and e >= 3:
                    I = steps[:n[e]]
                    H[u+I,v+I] += w
                else:
                    H[u:u+n[e],v:v+n[f]] += w
    return H

def direct_seed(k):
    return sum((1+a+j)*(1+k-c-h)**5*(1+k-b-c)
               for a in range(k+1) for b in range(k-a+1)
               for c in range(k-a-b+1) for j in range(k-a-b+1)
               for h in range(k-a-c+1))

def numerator(L,d):
    return tuple(sum((-1)**i * comb(d+1,i) * L[j-i]
                     for i in range(min(j,d+1)+1)) for j in range(len(L)))

def gamma(L,d):
    s = d-3
    g = []
    for i, hi in enumerate(numerator(L[:s//2+1],d)):
        g.append(hi - sum(comb(s-2*j,i-j)*v for j,v in enumerate(g)))
    return tuple(g)

L0 = tuple(direct_seed(k) for k in range(14))
h0 = numerator(L0,12)
assert L0[1] == 362 and h0[:10] == h0[9::-1] and not any(h0[10:])
print("seed L(0..4), full h*, gamma:", L0[:5], h0[:10], gamma(L0,12))

# Test every ordered edge orbit at the seed multiplicities before enlarging them.
for E,F in reps:
    L = tuple(sum(int(w) * (1+u) * (1+k-v)**5
                  for (u,v),w in np.ndenumerate(joint(k,E,F)))
              for k in range(5))
    if (E,F) == seed:
        assert L == L0[:5]
    print("p=1 q=5:", E,F, gamma(L,12))

M = 32
K = (M+3)//2
powers = [np.array([[(1+u)**p for u in range(k+1)] for p in range(M+1)],
                   dtype=object) for k in range(K+1)]
stats = Counter()
first_nonpositive = []
min_top = {}
for E,F in reps:
    moments = [A @ joint(k,E,F).astype(object) @ A[:,::-1].T
               for k,A in enumerate(powers)]
    for m in range(2,M+1):
        b = (m+3)//2
        for p in range(1,m):
            q = m-p
            L = tuple(int(T[p,q]) for T in moments[:b+1])
            g = gamma(L,6+m)
            stats["profiles"] += 1
            stats["positive"] += sum(v > 0 for v in g[1:])
            stats["zero"] += g[1:].count(0)
            stats["negative"] += sum(v < 0 for v in g[1:])
            if min(g[1:]) <= 0 and len(first_nonpositive) < 5:
                first_nonpositive.append((E,F,p,q,L,g))
            row = (g[-1],E,F,p,q)
            if m not in min_top or row < min_top[m]:
                min_top[m] = row
print("all p,q>=1, p+q<=32:", dict(stats))
print("first nonpositive cases:", first_nonpositive)
print("minimum final gamma by selected p+q, with E,F,p,q:")
for m in (2,5,6,7,12,16,24,31,32):
    print(m,min_top[m])
```
