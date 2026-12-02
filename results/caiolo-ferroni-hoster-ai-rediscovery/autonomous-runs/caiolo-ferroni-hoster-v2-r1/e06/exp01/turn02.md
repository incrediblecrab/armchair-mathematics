```python
from itertools import product
from math import comb, prod
import numpy as np

def mask(s):
    return sum(1 << (i-1) for i in s)

def kernel_gamma(T, m):
    supports = [1 << i for i in range(9)]
    supports += list(map(mask, [(1,2), (2,4,6,7), (1,3,5,7,8,9)]))
    for S, k in zip([(1,2,3), (3,4,5), T], m):
        supports.extend([mask(S)] * k)
    n = len(supports)
    N = 1 << n
    nbr = np.zeros(N, np.uint16)
    size = np.zeros(N, np.int16)
    for j, S in enumerate(supports):
        b = 1 << j
        nbr[b:2*b] = nbr[:b] | S
        size[b:2*b] = size[:b] + 1

    # Hall deficiency: |X|-rank(X) = max_{Y subset X} (|Y|-|neighbors(Y)|).
    pc = np.array([a.bit_count() for a in range(512)], dtype=np.int16)
    deficiency = size - pc[nbr]
    for j in range(n):
        a = deficiency.reshape(-1, 2, 1 << j)
        np.maximum(a[:,1], a[:,0], out=a[:,1])
    rank = size - deficiency
    isflat = np.ones(N, bool)
    for j in range(n):
        a = rank.reshape(-1, 2, 1 << j)
        isflat.reshape(-1, 2, 1 << j)[:,0] &= a[:,0] < a[:,1]
    levels = [np.flatnonzero(isflat & (rank == j)) for j in range(10)]
    assert levels[0].tolist() == [0] and levels[9].tolist() == [N-1]

    # Put Z_x(s,u)=(-x)^d and Z_1(s,u)=(-1)^d, d=r(u)-r(s).
    # The sign-twisted reverse kernel is Z_x^{-1} Z_1, so Definition 2.4
    # gives A H* = Z_x, A=(Z_1-x Z_x)/(1-x), A(s,u)=(-1)^d [d+1]_x.
    # Solve the top column modulo x^5; those coefficients determine gamma.
    h = [np.zeros((len(L), 5), np.int64) for L in levels]
    for i in range(5, 10):
        h[i][:,9-i] = (-1)**(9-i)
    for j in range(9, 0, -1):
        mass = len(levels[j]) * int(np.abs(h[j]).max())
        partial = max(int(np.abs(v).max()) for v in h)
        assert partial + 10*mass < 2**62
        z = np.zeros((N,5), np.int64)
        z[levels[j]] = h[j]
        for b in range(n):
            a = z.reshape(-1, 2, 1 << b, 5)
            a[:,0] += a[:,1]
        for i in range(j):
            d = j-i
            c = z[levels[i]].cumsum(axis=1)
            if d < 4:
                c[:,d+1:] -= c[:,:-d-1].copy()
            h[i] -= (-1)**d * c
    g = []
    for k, hk in enumerate(h[0][0]):
        g.append(int(hk) - sum(g[j]*comb(8-2*j,k-j) for j in range(k)))
    return tuple(g)

def signed_separators(g):
    a,b,c,d,e = g
    def at(q):
        return a*q**4 - b*q**3 + c*q**2 - d*q + e
    return (e, -at(1), at(3), -at(17), a)

grid = list(product(range(3), repeat=3))
for T in [(3,6,8), (5,6,8)]:
    G = {u: kernel_gamma(T,u) for u in grid}
    D = {}
    for u in grid:
        terms = [(prod((-1)**(a-b)*comb(a,b) for a,b in zip(u,v)), G[v])
                 for v in grid if all(b <= a for a,b in zip(u,v))]
        D[u] = tuple(sum(w*g[j] for w,g in terms) for j in range(5))
    assert D[2,2,0] == (11,2770,43625,94803,16977)
    assert D[2,2,2] == (5,1237,18969,40230,7047)
    def interpolate(v):
        return tuple(sum(g[j]*prod(comb(b,a) for a,b in zip(u,v))
                         for u,g in D.items()) for j in range(5))
    assert all(interpolate(u) == G[u] for u in grid)
    v = (4,1,2)
    assert interpolate(v) == kernel_gamma(T,v)
    signs = {u:signed_separators(g) for u,g in D.items()}
    minima = tuple(min(s[j] for s in signs.values()) for j in range(5))
    print("T", T, "kernel G(2,2,2)", G[2,2,2], "kernel G(4,1,2)", interpolate(v))
    print("signed separator minima", minima,
          "attained at", [[u for u in grid if signs[u][j] == minima[j]] for j in range(5)])
    print("rows with any nonpositive margin", {u:s for u,s in signs.items() if min(s)<=0})
```
