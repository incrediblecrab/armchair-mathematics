```python
from itertools import product
from math import comb, prod
from fractions import Fraction

N = (3, 14, 28, 56, 33)
K = tuple(n.bit_count() for n in N)
grid = (3, 8, 64, 512)
cuts = [(j.bit_count(), [i for i,n in enumerate(N) if n & ~j]) for j in range(64)]
rank = {u:min(k+sum(u[i] for i in I) for k,I in cuts)
        for u in product(*(range(k+1) for k in K))}
P = sorted((u for u in rank if all(
    rank[u[:i]+(v+1,)+u[i+1:]] > rank[u]
    for i,v in enumerate(u) if v<K[i])), key=lambda u:(rank[u],u))
r = [rank[u] for u in P]
assert P[0] == (0,)*5 and P[-1] == K and r[-1] == 6
edges = [[i for i in range(j) if all(v<=w for v,w in zip(P[i],u))]
         for j,u in enumerate(P)]
print("Flat profiles by rank:", [r.count(i) for i in range(7)], flush=True)

def compute(a,b,c):
    m = (a,b,3,c,2)
    U = [tuple(n if v==k else v for n,k,v in zip(m,K,u)) for u in P]
    below = [[(i,prod(comb(w,v) for v,w in zip(U[i],U[j]))) for i in E]
             for j,E in enumerate(edges)]

    # Count chains strictly below each fixed upper flat by proper-rank mask.
    flags = []
    for E in below:
        f = {0:1}
        for i,n in E:
            if i:
                bit = 1 << (r[i]-1)
                for mask,z in flags[i].items():
                    s = mask | bit
                    f[s] = f.get(s,0)+n*z
        flags.append(f)
    beta = [flags[-1].get(s,0) for s in range(32)]
    for bit in (1,2,4,8,16):
        for s in range(32):
            if bit & s:
                beta[s] -= beta[s^bit]
    g = tuple(sum(beta[31^s] for s in range(16)
                  if s.bit_count()==k and not (s & (s<<1))) for k in range(3))

    # From the definitions, with weighted zeta Z(y)_ij = down_ij*y^gap:
    # H* = L^{-1} Z(-x), L_ij = down_ij*(-1)^gap*(1+x+...+x^gap).
    # Independent triangular solves at six points certify the degree-five polynomial.
    for x in (0,1,-1,2,-2,3):
        q = [(-1)**d*sum(x**k for k in range(d+1)) for d in range(7)]
        row = [1]
        for j in range(1,len(P)):
            row.append(-sum(row[i]*n*q[r[j]-r[i]] for i,n in below[j]))
        h = row[-1]+sum(row[i]*n*(-x)**(6-r[i]) for i,n in below[-1])
        assert h == sum(z*x**k*(1+x)**(5-2*k) for k,z in enumerate(g))
    return g

rows = {}
for p in product(grid,repeat=3):
    A,B,C = g = compute(*p)
    D = B*B-4*A*C
    rows[p] = (Fraction(D,B*B),g,D)
print("D negative/zero/positive:", [sum((d>0)-(d<0)==s for _,_,d in rows.values())
                                      for s in (-1,0,1)])
print("gamma coefficient minima:", [min(g[i] for _,g,_ in rows.values()) for i in range(3)])
for name,op in (("minimum",min),("maximum",max)):
    q = op(v[0] for v in rows.values())
    print(name, [(p,g,d,q) for p,(v,g,d) in rows.items() if v==q])
for i in range(3):
    steps = [rows[p[:i]+(grid[j+1],)+p[i+1:]][0]-v[0]
             for p,v in rows.items() for j in [grid.index(p[i])] if j<3]
    print("Increase","abc"[i],"ratio falls/equal/rises:",
          [sum((z>0)-(z<0)==s for z in steps) for s in (-1,0,1)])
for k in (1,2,3,4,5,8,10):
    hi = max(k*k*A-k*B+C for _,(A,B,C),_ in rows.values())
    if hi < 0:
        print("Common separator -1/"+str(k), "max k^2 G(-1/k):",hi)
for p,(v,g,d) in rows.items():
    if d<=0:
        print("Collision or candidate:",p,g,d)
```
