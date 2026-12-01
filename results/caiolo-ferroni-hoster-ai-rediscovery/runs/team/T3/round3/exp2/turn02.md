```python
from fractions import Fraction
from itertools import combinations
from math import comb

def gamma_from_circuits(n, blocks):
    E = (1 << n) - 1
    def mask(points):
        return sum(1 << p for p in points)

    assert all(len(set(A) & set(B)) <= 1 for A, B in combinations(blocks, 2))
    triples = {mask(T) for B in blocks for T in combinations(B, 3)}
    circuits = set(triples)
    for Q in combinations(range(n), 4):
        if all(mask(T) not in triples for T in combinations(Q, 3)):
            circuits.add(mask(Q))

    # Complements of unions of circuits of N are exactly the flats of M.
    unions = {0}
    for C in circuits:
        unions.update([U | C for U in unions])
    flats = sorted(E ^ U for U in unions)
    assert flats[0] == 0 and flats[-1] == E
    rank, aug = {0: 0}, {0: [1]}
    for F in flats[1:]:
        layers = {}
        S = (F-1) & F
        while True:
            if S in rank:
                j = rank[S]
                if j not in layers:
                    layers[j] = [0]*(j+1)
                for i, c in enumerate(aug[S]):
                    layers[j][i] += c
            if S == 0:
                break
            S = (S-1) & F
        r = 1 + max(layers)
        rank[F] = r
        A = [0]*(r+1)
        for j, V in layers.items():
            k = r-j
            sign = (-1)**(k+1)
            for i, c in enumerate(V):
                for e in range(k+1):
                    A[i+e] += sign*c
        aug[F] = A

    # Propositions 4.6 and 4.7, with ranks inferred solely from flat inclusion.
    assert r == n-3
    H = aug[E].copy()
    for j, V in layers.items():
        k = r-j
        for i, c in enumerate(V):
            H[i+k] += (-1)**k*c
    assert H.pop() == 0 and H == H[::-1]
    residual = H.copy()
    G = []
    for j in range((r-1)//2+1):
        g = residual[j]
        G.append(g)
        for i in range(r-2*j):
            residual[j+i] -= g*comb(r-1-2*j,i)
    assert not any(residual)
    return tuple(G), tuple(H), len(flats)

def constraints(G):
    a,b,c,d = G
    return (a, d, 8*a-4*b+2*c-d, -(1000*a-100*b+10*c-d))

for n in (10, 11):
    U, _, _ = gamma_from_circuits(n, [])
    B = comb(n,2)
    vertices = {0: U}
    corrections = {}
    for h in range(3,n-2):
        Q, _, _ = gamma_from_circuits(n, [tuple(range(h))])
        corrections[h] = tuple(q-u for q,u in zip(Q,U))
        vertices[h] = tuple(u + Fraction(B,comb(h,2))*v for u,v in zip(U,corrections[h]))
    print("n",n,"independent U and deltas:",U,corrections)
    # Vertices of the entire real simplex sum binom(h,2)*b_h <= B.
    bounds = [min((constraints(G)[i],h) for h,G in vertices.items()) for i in range(4)]
    print("sharp simplex minima (value,vertex) for G(0), [t^3]G, 8G(-1/2), -1000G(-1/10):",bounds)
    assert all(v > 0 for v,h in bounds)
    for blocks in ([tuple(range(n-3)), (0,n-3,n-2,n-1)],
                   [(0,1,2,3), (0,4,5,6), (1,4,7), (2,5,8), (3,6,9)]):
        G,H,count = gamma_from_circuits(n, blocks)
        assert G == tuple(u+sum(corrections[len(L)][i] for L in blocks) for i,u in enumerate(U))
        a,b,c,d = G
        D = b*b*c*c-4*d*b**3-4*a*c**3-27*a*a*d*d+18*a*b*c*d
        print("blocks",blocks,"flats",count,"G",G,"H*",H,"D",D)
```
