```python
from itertools import product
from math import comb
import numpy as np
import sympy as sp

def full_lattice(links):
    edges = [(i, i) for i in range(6)] + links
    N = 1 << len(edges)
    rank = np.zeros(N, dtype=np.int8)
    for s in range(1, N):
        parent = list(range(6))
        cyclic = [False]*6
        bits = s
        while bits:
            b = bits & -bits
            bits -= b
            i, j = edges[b.bit_length()-1]
            while parent[i] != i:
                i = parent[i]
            while parent[j] != j:
                j = parent[j]
            if i == j:
                cyclic[i] = True
            else:
                parent[j] = i
                cyclic[i] |= cyclic[j]
        rank[s] = 6 - sum(parent[i] == i and not cyclic[i] for i in range(6))
    masks = np.arange(N, dtype=np.int32)
    closed = np.ones(N, dtype=bool)
    for i in range(len(edges)):
        b = 1 << i
        closed &= ((masks & b) != 0) | (rank[masks | b] > rank)
    return masks[closed], rank

def flag_gamma(flats, rank):
    groups = [flats[rank[flats] == k] for k in range(7)]
    C = [None]
    for k in range(1, 7):
        a = np.ones((len(groups[k]), 1 << (k-1)), dtype=np.int64)
        for j in range(1, k):
            below = (groups[k][:, None] & groups[j]) == groups[j]
            a[:, (1 << (j-1)):(1 << j)] = below @ C[j]
        C.append(a)
    # Each flag count fits in int64: it is bounded by the number of
    # maximal chains, at most 15^6 by choosing a new edge at each cover.
    beta = list(map(int, C[6][0]))
    for bit in (1, 2, 4, 8, 16):
        for s in range(32):
            if s & bit:
                beta[s] -= beta[s ^ bit]
    g = [0]*3
    for s in range(16):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[31 ^ s]
    return g

def kernel_check(flats, rank):
    F = sorted(map(int, flats), key=lambda s:(rank[s], s))
    R = list(map(int, rank[F]))
    down = [[k for k in range(j) if F[k] & t == F[k]] for j,t in enumerate(F)]
    H = {len(F)-1:(1,)}
    for i in reversed(range(len(F)-1)):
        mu = {i:1}
        h = [0]*(6-R[i])
        for j in range(i+1, len(F)):
            if F[i] & F[j] != F[i]:
                continue
            d = R[j]-R[i]
            p = [0]*(d+1)
            for k in down[j]:
                if k in mu:
                    p[R[k]-R[i]] += mu[k]
            p[d] = mu[j] = -sum(p)
            acc = 0
            for z in range(d):
                acc -= p[z]
                for e,c in enumerate(H[j]):
                    h[z+e] += (-1)**d * acc*c
        H[i] = tuple(h)
    return H[0]

m,n = sp.symbols("m n")
templates = [
    ("K24", [(i,j) for i in range(2) for j in range(2,6)], 4),
    ("cycle_matching", [(i,(i+1)%6) for i in range(6)] +
                       [(i,i+3) for i in range(3)], 6)
]
for name,links,split in templates:
    allflats, rank = full_lattice(links)
    L = len(links)
    values = []
    for mask in range(1 << L):
        # Flats of a restriction are the distinct intersections with its ground set.
        retained = 63 | (mask << 6)
        flats = np.unique(allflats & retained)
        values.append(flag_gamma(flats, rank))
    a,b,c = values[-1]
    h = kernel_check(allflats, rank)
    assert h == (a,5*a+b,10*a+3*b+c,10*a+3*b+c,5*a+b,a)
    print(name, "unit flat counts", np.bincount(rank[allflats]).tolist(),
          "unit H from kernel", h, flush=True)

    # In the contraction recurrence, every chosen link joins two currently
    # distinct blocks. The chosen original links therefore form a forest:
    # multi-affine in the individual bundle weights, degree at most five.
    # Recover all coefficients from the Boolean cube, independently of
    # the previous total-degree interpolation on positive pairs.
    for j in range(L):
        for s in range(1 << L):
            if s & (1 << j):
                values[s] = [x-y for x,y in zip(values[s], values[s ^ (1 << j)])]
    G = [0]*3
    for s,coef in enumerate(values):
        i = (s & ((1 << split)-1)).bit_count()
        j = (s >> split).bit_count()
        if i+j > 5:
            assert coef == [0,0,0]
        if any(coef):
            for k,t in enumerate(coef):
                G[k] += t*m**i*n**j
    A,B,C = [sp.Poly(p,m,n) for p in G]
    D = B**2 - 4*A*C
    Q = 3*B - 9*A - C
    print("Q=-9 gamma(-1/3), ORIGINAL powers m^i n^(d-i), i=0..d:")
    for d in range(6):
        print([Q.coeff_monomial((i,d-i)) for i in range(d+1)])
    for label,P in [("A",A),("B",B),("C",C),("Q",Q),("D",D)]:
        print(label, "nonzero coefficients",len(P.coeffs()),"min",min(P.coeffs()),
              "constant",P.coeff_monomial((0,0)), "at (1,1)",P.eval({m:1,n:1}))
```
