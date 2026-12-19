```python
from math import gcd, prod, isqrt

P = (2, 3, 5, 7, 11, 13)

def gram(rows):
    n = len(rows)
    d = [1] * (n+1)
    L = [[0]*(n+1) for _ in range(n+1)]
    for i in range(1, n+1):
        for j in range(1, i+1):
            t = sum(a*b for a,b in zip(rows[i-1], rows[j-1]))
            for h in range(1, j):
                t = (d[h]*t-L[i][h]*L[j][h])//d[h-1]
            if j == i:
                d[i] = t
            else:
                L[i][j] = t
    return d, L

def reduce_basis(rows):
    d, L = gram(rows)
    n = len(rows)
    V = [None] + [r[:] for r in rows]
    k = 2
    while k <= n:
        for j in range(k-1, 0, -1):
            q = (2*L[k][j]+d[j])//(2*d[j])
            if q:
                V[k] = [x-q*y for x,y in zip(V[k], V[j])]
                L[k][j] -= q*d[j]
                for h in range(1, j):
                    L[k][h] -= q*L[j][h]
        D, t = d[k-1], L[k][k-1]
        newD = (d[k-2]*d[k]+t*t)//D
        if 4*newD >= 3*D:
            k += 1
            continue
        V[k], V[k-1] = V[k-1], V[k]
        for j in range(1, k-1):
            L[k][j], L[k-1][j] = L[k-1][j], L[k][j]
        for h in range(k+1, n+1):
            x, y = L[h][k-1], L[h][k]
            L[h][k-1] = (t*x+d[k-2]*y)//D
            L[h][k] = (d[k]*x-t*y)//D
        d[k-1] = newD
        k = max(2, k-1)
    assert gram(V[1:]) == (d, L)
    return V[1:], d

def valuation_cut(p, B):
    # For p^k dividing one term, the ratio of the other terms is +/-1 mod p^k.
    # Raising to E kills the sign and gives 1 mod M^2. On p-units,
    # (r^E-1)/M mod M is additive under multiplication.
    others = [r for r in P if r != p]
    M, k = 1, 0
    while M <= (100*B)**5:
        M *= p
        k += 1
    while True:
        E = (p-1)*M
        raw = [pow(r,E,M*M)-1 for r in others]
        assert all(t % M == 0 for t in raw)
        c = [t//M for t in raw]
        g = gcd(M,*c)
        m = M//g
        c = [t//g for t in c]
        j = next(j for j in range(5) if c[j]%p)
        c[j], c[-1] = c[-1], c[j]
        inv = pow(c[-1],-1,m)
        rows = [[int(h==i) for h in range(4)]+[-c[i]*inv % m]
                for i in range(4)] + [[0,0,0,0,m]]
        V, d = reduce_basis(rows)
        assert d[-1] == m*m
        assert all(sum(x*y for x,y in zip(r,c))%m == 0 for r in V)
        # Last nonzero basis coefficient gives a Gram-Schmidt lower bound.
        norm2floor = min(d[i+1]//d[i] for i in range(5))
        if norm2floor > 5*B*B:
            return k-1, isqrt(norm2floor//(B*B))
        M *= p**4
        k += 4

# Deliberately loose starting exponent bound; keep it explicit and separate
# from the lattice certificates so the needed global height input is clear.
B = 10**120
for stage in range(6):
    cuts = [valuation_cut(p,B) for p in P]
    bounds = [x[0] for x in cuts]
    print("input exponent bound", B, "output bounds", bounds,
          "certified floor norm/B lower bounds", [x[1] for x in cuts], flush=True)
    if max(bounds) >= B:
        break
    B = max(bounds)
```
