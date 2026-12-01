```python
from itertools import product, combinations_with_replacement
from math import comb, prod
from fractions import Fraction
import sympy as sp

N = (0b000111, 0b011100, 0b110001, 1, 4, 16)
cap = (3, 3, 3, 1, 1, 1)
types = list(product(*(range(k + 1) for k in cap)))

def matching_rank(p):
    elements = [mask for count, mask in zip(p, N) for _ in range(count)]
    owner = [-1] * 6
    def augment(e, seen):
        for j in range(6):
            if elements[e] >> j & 1 and j not in seen:
                seen.add(j)
                if owner[j] == -1 or augment(owner[j], seen):
                    owner[j] = e
                    return True
        return False
    return sum(augment(e, set()) for e in range(len(elements)))

rank = {p: matching_rank(p) for p in types}
for p in types:
    assert rank[p] == min(t.bit_count() + sum(k for k, n in zip(p, N) if n & ~t)
                          for t in range(64))
flats = sorted((p for p in types if all(
    rank[p[:i] + (p[i]+1,) + p[i+1:]] > rank[p]
    for i in range(6) if p[i] < cap[i])), key=rank.get)
assert flats[-1] == cap and rank[cap] == 6
lower = [[j for j, p in enumerate(flats[:i]) if rank[p] and
          all(a <= b for a, b in zip(p, q))] for i, q in enumerate(flats)]
print("Flat types by rank:", [sum(rank[p] == d for p in flats) for d in range(7)])

def gamma(m):
    sizes = [tuple(m[i] if p[i] == 3 else p[i] for i in range(3)) for p in flats]
    flags = []
    for i, q in enumerate(flats):
        f = {0: 1}
        for j in lower[i]:
            mult = prod(comb(b, a) for a, b in zip(sizes[j], sizes[i]))
            bit = 1 << (rank[flats[j]] - 1)
            for mask, n in flags[j].items():
                f[mask | bit] = f.get(mask | bit, 0) + mult*n
        flags.append(f)
    h = [flags[-1].get(mask, 0) for mask in range(32)]
    for bit in (1, 2, 4, 8, 16):
        for mask in range(32):
            if mask & bit:
                h[mask] -= h[mask ^ bit]
    assert min(h) >= 0
    return tuple(sum(h[31 ^ s] for s in range(16)
                     if s.bit_count() == k and not (s & (s << 1)))
                 for k in range(3))

I = list(product(range(3), repeat=3))
grid = {i: gamma(tuple(3+k for k in i)) for i in I}
assert all(grid[i] == grid[tuple(sorted(i))] for i in I)
D = {}
for i in I:
    D[i] = tuple(sum((-1)**(sum(i)-sum(j)) * prod(comb(b,a) for b,a in zip(i,j))
                     * grid[j][s] for j in product(*(range(k+1) for k in i)))
                 for s in range(3))
print("Unordered index: grid gamma at 3+index; mixed forward differences at (3,3,3)")
for i in combinations_with_replacement(range(3), 3):
    print(i, grid[i], D[i])

for m in [(3,6,9), (8,4,7), (15,11,6)]:
    direct = gamma(m)
    assert direct == tuple(sum(prod(comb(b-3,k) for b,k in zip(m,i))*D[i][s]
                               for i in I) for s in range(3))
    print("Off-grid:", m, direct)

u,v,w = sp.symbols("u v w")
P = lambda z: sp.Poly(z, u,v,w, domain=sp.QQ)
for label, y in (("independent shifts",(u,v,w)), ("ordered shifts",(u,u+v,u+v+w))):
    B = [[P(1),P(z),P(z*(z-1)/2)] for z in y]
    basis = {i: prod(B[j][k] for j,k in enumerate(i)) for i in I}
    g = [sum((D[i][s]*basis[i] for i in I),P(0)) for s in range(3)]
    disc = g[1]**2 - 4*g[0]*g[2]
    for name,p in zip(("g0","g1","g2","Delta"),[*g,disc]):
        c = p.coeffs()
        print(label,name,"degree/terms/negative/minCoeff/constant:",
              p.total_degree(),len(c),sum(1 for z in c if z < 0),min(c),p.TC())

active = [d for d in D.values() if any(d)]
for k in (1,2,3,4,5,6,8,10,12,16,24,32,48,64):
    vals = [k*k*a-k*b+c for a,b,c in active]
    print("k, range of Newton coefficients of k^2 G(-1/k):",k,min(vals),max(vals))

a,b,c = grid[(0,0,0)]
print("Base H* ascending:",(a,5*a+b,10*a+3*b+c,10*a+3*b+c,5*a+b,a),
      "Delta:", b*b-4*a*c)
```
