```python
from collections import defaultdict, Counter
from itertools import combinations
from math import gcd
import sympy as sp

x = sp.symbols("x")
groups = defaultdict(list)
half = {}
for n in range(3, 5*191+1):
    D = int(sp.totient(n))
    if 6 <= D <= 191:
        h = tuple(map(int, sp.cyclotomic_poly(n, x, polys=True).all_coeffs()))
        assert h == h[::-1] and len(h) == D+1
        half[n] = h[D//2:]
        groups[D].append(n)
groups = {D: ns for D, ns in groups.items() if len(ns) >= 2}

def signed_norm(v, Y):
    A, B, C = v, Y(v), Y(Y(v))
    return (A[0]*(B[1]*C[2]-B[2]*C[1])
            + A[1]*(B[2]*C[0]-B[0]*C[2])
            + A[2]*(B[0]*C[1]-B[1]*C[0]))

reps = [(0,-2,2), (0,-1,1), (1,-3,-4), (1,-1,1), (2,-1,-3)]
contents = Counter()
near = []
for a0,b0,c0 in reps:
    for a,b,c in [(a0,b0,c0), (-a0,b0,-c0)]:
        def Y(v):
            i,j,k = v
            return -c*k, i-b*k, j-a*k
        P = [(2,0,0), (0,1,0)]
        while len(P) <= max(groups)//2:
            P.append(tuple(i-j for i,j in zip(Y(P[-1]),P[-2])))
        for D,ns in sorted(groups.items()):
            vs, norms = {}, {}
            for n in ns:
                h = half[n]
                v = tuple((h[0] if j==0 else 0)
                          + sum(h[i]*P[i][j] for i in range(1,len(h)))
                          for j in range(3))
                vs[n] = v
                norms[n] = signed_norm(v,Y)
                assert norms[n] != 0
            for n,m in combinations(ns,2):
                v = tuple(i+j for i,j in zip(vs[n],vs[m]))
                contents[gcd(*v)] += 1
                bound = 8 if m == 2*n and n%2 else 1
                if norms[n] == -norms[m] and bound % abs(norms[n]) == 0:
                    near.append(((a,b,c),D,n,m,norms[n],norms[m],v))

print("Signed-norm near misses: (trace, D, n, m, norms n and m, centered sum mod trace)")
for row in near:
    print(*row)
print("Exact comparisons, zero remainders:",sum(contents.values()),contents[0])
p = next(int(p) for p in sp.primerange(2,10000)
         if all(g%p != 0 for g in contents))
print("Smallest prime excluding all finite cases:",p)
print("Number of zero remainders modulo each prime through the certificate prime:",
      [(q,sum(mult for g,mult in contents.items() if g%q==0))
       for q in sp.primerange(2,p+1)])
```
