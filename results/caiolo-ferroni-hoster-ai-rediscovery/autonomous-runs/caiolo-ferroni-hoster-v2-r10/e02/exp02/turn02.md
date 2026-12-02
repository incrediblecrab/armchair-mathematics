```python
from itertools import product
from math import comb, prod
from fractions import Fraction

N = (3, 14, 28, 56, 33)
K = tuple(n.bit_count() for n in N)
grid = (3, 8, 64, 512)
cuts = [(j.bit_count(), [i for i, n in enumerate(N) if n & ~j])
        for j in range(64)]
rank = {u: min(k + sum(u[i] for i in outside) for k, outside in cuts)
        for u in product(*(range(k+1) for k in K))}
P = sorted((u for u in rank if all(
    rank[u[:i] + (v+1,) + u[i+1:]] > rank[u]
    for i, v in enumerate(u) if v < K[i])), key=lambda u: (rank[u], u))
r = [rank[u] for u in P]
top = len(P)-1
assert P[0] == (0,)*5 and P[top] == K and r[top] == 6
pairs = [(i,j) for j,w in enumerate(P) for i in range(j)
         if all(v <= z for v,z in zip(P[i],w))]
print("Flat profiles by rank:", [r.count(k) for k in range(7)], flush=True)

def gamma(p):
    a,b,c = p
    m = (a,b,3,c,2)
    U = [tuple(n if v == k else v for n,k,v in zip(m,K,u)) for u in P]
    orbit = [prod(comb(n,v) for n,v in zip(m,u)) for u in U]
    above, below = ([[] for _ in P] for _ in range(2))
    for i,j in pairs:
        u,w = U[i],U[j]
        up = prod(comb(n-v,z-v) for n,v,z in zip(m,u,w))
        down = prod(comb(z,v) for z,v in zip(w,u))
        assert orbit[i]*up == orbit[j]*down
        above[i].append((j,up))
        below[j].append((i,down))

    # Chains of each proper-rank set strictly above a fixed flat.
    flags = [{} for _ in P]
    for i in reversed(range(top)):
        f = {0:1}
        for j,n in above[i]:
            if j != top:
                bit = 1 << (r[j]-1)
                for mask,val in flags[j].items():
                    s = mask | bit
                    f[s] = f.get(s,0) + n*val
        flags[i] = f
    beta = [flags[0].get(mask,0) for mask in range(32)]
    for bit in (1,2,4,8,16):
        for mask in range(32):
            if bit & mask:
                beta[mask] -= beta[mask ^ bit]
    g = [0]*3
    for s in range(16):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[31 ^ s]

    # Direct definition check with downward multiplicities. Z(y) is
    # weighted zeta times y^rank_difference; the dual kernel is
    # Z(-x)^(-1) Z(-1). Thus H* = L^(-1) Z(-x), with
    # L = (x Z(-x) - Z(-1))/(x-1), a polynomial matrix even at x=1.
    for x in (0,-1,1,-2,2,3):
        h = [(-1)**d * sum(x**k for k in range(d+1)) for d in range(7)]
        row = [1] + [0]*top
        for j in range(1,top+1):
            row[j] = -sum(row[i]*n*h[r[j]-r[i]] for i,n in below[j])
        value = sum(v*n*(-x)**(6-d) for v,n,d in zip(row,orbit,r))
        assert value == sum(g[k]*x**k*(1+x)**(5-2*k) for k in range(3)), (p,x)
    return tuple(g)

rows = {}
for p in product(grid, repeat=3):
    a,b,c = g = gamma(p)
    D = b*b-4*a*c
    rows[p] = (Fraction(D,b*b),g,D)
print("Cases:",len(rows),"negative/zero/positive discriminants:",
      [sum((D>0)-(D<0)==s for _,_,D in rows.values()) for s in (-1,0,1)])
print("Coefficient minima:",[min(g[k] for _,g,_ in rows.values()) for k in range(3)])
for name,op in (("minimum",min),("maximum",max)):
    q = op(v[0] for v in rows.values())
    print(name,[(p,g,D,q) for p,(v,g,D) in rows.items() if v==q])
for i in range(3):
    changes = []
    for p,(v,_,_) in rows.items():
        j = grid.index(p[i])
        if j < 3:
            q = p[:i]+(grid[j+1],)+p[i+1:]
            changes.append(rows[q][0]-v)
    print("Increase","abc"[i],"ratio falls/equal/rises:",
          [sum((d>0)-(d<0)==s for d in changes) for s in (-1,0,1)])
for k in (1,2,3,4,5,8,10):
    v = max(k*k*a-k*b+c for _,(a,b,c),_ in rows.values())
    if v < 0:
        print("Common separator -1/"+str(k)+": max k^2 G(-1/k) =",v)
for p,(v,g,D) in rows.items():
    if D <= 0:
        print("Nonpositive discriminant:",p,g,D)
```
