```python
from functools import cache
from itertools import product
from math import comb
from sympy.polys.rings import ring
from sympy import ZZ

R, u, v = ring("u,v", ZZ)
q, s = u + 2, v + 2
zero, one = R.zero, R.one

def gaussians(n, t):
    g = [[one]]
    for a in range(1, n + 1):
        g.append([one] + [g[a-1][i-1] + t**i * g[a-1][i]
                          for i in range(1, a)] + [one])
    return g

def compute(A, B, delete):
    types = sorted((t for t in product(range(A+1), range(B+1), range(2))
                    if not (delete and t == (0, 0, 1))), key=sum)
    rank = list(map(sum, types))
    n, r = len(types), rank[-1]
    g, f = gaussians(A, q), gaussians(B, s)
    Z = []
    for a, b, h in types:
        Z.append({l: g[a][i]*f[b][j]*(q**i*s**j)**(h-k)
                  for l, (i, j, k) in enumerate(types)
                  if i <= a and j <= b and k <= h})

    # Count chains in a fixed upper flat by choosing their largest proper flat.
    @cache
    def flags(t, mask):
        if not mask:
            return one
        d = mask.bit_length()
        rest = mask ^ (1 << (d-1))
        return sum((z*flags(l, rest) for l, z in Z[t].items()
                    if rank[l] == d), zero)

    full = (1 << (r-1)) - 1
    beta = [flags(n-1, mask) for mask in range(full+1)]
    for bit in range(r-1):
        for mask in range(full+1):
            if mask & (1 << bit):
                beta[mask] = beta[mask] - beta[mask ^ (1 << bit)]
    G = [zero for _ in range((r-1)//2 + 1)]
    for mask in range(1 << (r-2)):
        if not (mask & (mask << 1)):
            j = mask.bit_count()
            G[j] = G[j] + beta[full ^ mask]

    # Independent computation from Definitions 2.4, 2.8 and 3.1.
    # Rows are upper types, so convolution reverses matrix multiplication.
    M, H = [], []
    for t, row in enumerate(Z):
        mu = {t: one}
        for k, z in row.items():
            if k != t:
                for l, m in M[k].items():
                    mu[l] = mu.get(l, zero) - z*m
        M.append(mu)
        if t == 0:
            H.append([one])
            continue
        K = {}
        for k, z in row.items():
            for l, m in M[k].items():
                if l == t:
                    continue
                d = rank[t] - rank[l]
                if l not in K:
                    K[l] = [zero]*(d+1)
                j = rank[k] - rank[l]
                K[l][j] = K[l][j] + (-1)**d*z*m
        h = [zero]*rank[t]
        for l, coeffs in K.items():
            assert sum(coeffs, zero) == zero
            reduced = zero
            for j, c in enumerate(coeffs[:-1]):
                reduced = reduced - c  # coefficient j after division by x-1
                for i, e in enumerate(H[l]):
                    h[i+j] = h[i+j] + reduced*e
        H.append(h)
    rebuilt = [zero]*r
    for j, c in enumerate(G):
        for k in range(r-2*j):
            rebuilt[j+k] = rebuilt[j+k] + comb(r-1-2*j, k)*c
    assert rebuilt == H[-1]
    return G, H[-1]

def disc(g):
    if len(g) == 3:
        c, b, a = g
        return b*b - 4*a*c
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def at(p, Q, S):
    return sum(int(c)*(Q-2)**i*(S-2)**j for (i,j), c in p.items())

def stats(p):
    return (len(p), sum(c < 0 for c in p.values()), int(min(p.values())),
            int(p.get((0,0), 0)))

for A, delete in [(3, True), (2, False)]:
    G, H = compute(A, 3, delete)
    D = disc(G)
    print("two-sum" if delete else "parallel connection")
    print("G(2,3) ascending:", [at(p,2,3) for p in G])
    print("H*(2,3) ascending:", [at(p,2,3) for p in H])
    print("discriminant(2,3):", at(D,2,3))
    print("shifted coefficient stats (nonzero, negative, min nonzero, constant):")
    print("gamma entries:", [stats(p) for p in G])
    print("discriminant:", stats(D), "bidegree:", tuple(max(m[i] for m in D) for i in (0,1)))
    slice2 = [int(D.get((0,j),0)) for j in range(max(j for i,j in D if i==0)+1)]
    print("q=2 discriminant in s-2: degree, min coefficient, leading:", len(slice2)-1, min(slice2), slice2[-1])
    if any(c < 0 for c in D.values()):
        orders = (2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32,49,64,81,125,256,1024)
        bad = next(((Q,S) for Q,S in product(orders,repeat=2) if at(D,Q,S)<0), None)
        print("negative-discriminant witness in grid:", bad)
        if bad:
            print("G, H*, discriminant:", [at(p,*bad) for p in G],
                  [at(p,*bad) for p in H], at(D,*bad))
```
