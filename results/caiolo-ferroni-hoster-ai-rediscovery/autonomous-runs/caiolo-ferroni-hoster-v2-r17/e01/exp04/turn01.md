```python
from itertools import product
from functools import cache
from math import comb, prod
from fractions import Fraction

f = [0 if s == 0 else 4 if s.bit_count() == 1 else
     5 if s.bit_count() == 2 and s != 12 else 6 for s in range(16)]
assert all(f[s] <= f[s | t] and f[s] + f[t] >= f[s & t] + f[s | t]
           for s, t in product(range(16), repeat=2))

# 4 denotes full. Capping an occupancy at 4 preserves rank since
# f(J union {i}) <= f(J)+4, so a minimizing J can absorb that block.
@cache
def rank(u):
    return min(f[s] + sum(u[i] for i in range(4) if not (s >> i) & 1)
               for s in range(16))

def flat(u):
    return all(rank(u[:i] + (a+1,) + u[i+1:]) > rank(u)
               for i, a in enumerate(u) if a < 4)

F = sorted(filter(flat, product(range(5), repeat=4)), key=rank)
r = list(map(rank, F))
assert F[0] == (0,)*4 and F[-1] == (4,)*4
edges = [[(j, tuple((k, a, b) for k, (a, b) in enumerate(zip(u, v))
                    if a < b < 4))
          for j, v in enumerate(F) if r[j] > r[i] and all(a <= b for a,b in zip(u,v))]
         for i,u in enumerate(F)]
print("flat types by rank:", [r.count(k) for k in range(7)])

def compute(m, n, check=False):
    sizes = (m,m,n,n)
    w = {(k,a,b): comb(N-a,b-a) for k,N in enumerate(sizes)
         for a in range(4) for b in range(a+1,4)}
    E = [[(j, prod(w[p] for p in factors)) for j,factors in row] for row in edges]
    flags = [{} for _ in F]
    flags[0][0] = 1
    for i, row in enumerate(E):
        for j, mult in row:
            bit = 0 if r[j] == 6 else 1 << (r[j]-1)
            dest = flags[j]
            for mask, count in flags[i].items():
                s = mask | bit
                dest[s] = dest.get(s,0) + mult*count
    h = [flags[-1][s] for s in range(32)]
    for bit in (1,2,4,8,16):
        for s in range(32):
            if s & bit:
                h[s] -= h[s ^ bit]
    A,B,C = (sum(h[31 ^ s] for s in range(16)
                 if not (s & (s << 1)) and s.bit_count() == k) for k in range(3))
    if check:
        # Direct definition check. With U=(zeta^rev)^sgn and V=zeta^sgn,
        # the twisted kernel is U^{-1} V, so ((xU-V)/(x-1)) H* = U.
        for x in (-3,-2,-1,0,1,2):
            q = [(-1)**d * sum(x**k for k in range(d+1)) for d in range(7)]
            col = [0]*len(F)
            for i in reversed(range(len(F))):
                col[i] = (-x)**(6-r[i]) - sum(mult*q[r[j]-r[i]]*col[j]
                                                for j,mult in E[i])
            assert col[0] == A*(1+x)**5 + B*x*(1+x)**3 + C*x*x*(1+x)
    return A,B,C,B*B-4*A*C

grid = {(m,n):compute(m,n,check=(m,n) in {(4,4),(4,16),(16,4),(16,16)})
        for m,n in product(range(4,17), repeat=2)}
for p in ((4,4),(4,16),(16,4),(16,16)):
    print(p, "A,B,C,discriminant:", grid[p])
print("minimum grid discriminant:", min((v[3],p) for p,v in grid.items()))
print("minimum grid B^2/(4AC):", min((Fraction(B*B,4*A*C),p)
                                       for p,(A,B,C,D) in grid.items()))

def diffs(seq):
    result = []
    while seq:
        result.append(seq[0])
        seq = [b-a for a,b in zip(seq,seq[1:])]
    return result

# Exact coefficients of binom(m-4,i) binom(n-4,j).
for k,name in enumerate(("A","B","C","discriminant")):
    rows = [diffs([grid[m,n][k] for n in range(4,17)]) for m in range(4,17)]
    coeff = {(i,j):c for j in range(13)
             for i,c in enumerate(diffs([row[j] for row in rows])) if c}
    neg = [(i,j,c) for (i,j),c in coeff.items() if c < 0]
    print(name, "support size, bidegree, total degree, min nonzero coefficient:",
          len(coeff), (max(i for i,j in coeff),max(j for i,j in coeff)),
          max(i+j for i,j in coeff), min(coeff.values()))
    print("negative coefficients:", neg[:15], "count:", len(neg))
    for m,n in ((17,19),(31,17)):
        val = sum(c*comb(m-4,i)*comb(n-4,j) for (i,j),c in coeff.items())
        assert val == compute(m,n)[k]
```
