```python
from collections import Counter, defaultdict
from itertools import combinations
from math import prod
import numpy as np

# State 2*h+e: intersection codimension h, determinant sign (-1)^e.
# The sign uses bases with a shared intersection basis and the determinant
# of the symplectic pairing on the complementary vectors. Since -1 is a
# square in F_5, reversing the pair preserves the sign.
def orbital_matrices(m):
    n = 2*(m+1)
    I = np.eye(n, dtype=object)
    flip = [i ^ 1 for i in range(n)]
    J = I[flip, :]
    c = [(5**h-1)//4 for h in range(m+1)]
    k = 5*c[m]
    b = [k-5*x for x in c]
    a = [4*x for x in c]

    # Neighbors are pencils through hyperplanes H of the current Lagrangian.
    # If H contains the intersection with the base, one move is inward
    # and four horizontal; otherwise all five are outward. On a geodesic
    # the pairing determinants multiply up to a square. The horizontal
    # pencil parameters run over F_5^*, two of each character.
    T = np.zeros((n,n), dtype=object)
    for h in range(m+1):
        for e in (0,1):
            s = 2*h+e
            if h:
                T[s,s-2] = c[h]
            T[s,s] = T[s,s^1] = a[h]//2
            if h < m:
                T[s,s+2] = b[h]

    pos = [I,T]
    for h in range(1,m):
        N = T @ pos[h] - b[h-1]*pos[h-1] - (a[h]//2)*(pos[h]+pos[h][:,flip])
        assert (N % c[h+1] == 0).all()
        pos.append(N // c[h+1])
    assert np.array_equal(T @ pos[m],
                          b[m-1]*pos[m-1]+(a[m]//2)*(pos[m]+pos[m][:,flip]))
    P = [M for U in pos for M in (U,U[:,flip])]
    assert np.array_equal(P[1],J)

    sizes = [1]
    for h in range(m):
        v,r = divmod(sizes[-1]*b[h],c[h+1])
        assert not r
        sizes.append(v)
    w = np.array([s for s in sizes for _ in range(2)],dtype=object)
    assert sum(w) == 2*prod(1+5**i for i in range(1,m+1))
    for t,M in enumerate(P):
        assert (M >= 0).all() and (M.sum(axis=1) == w[t]).all()
        assert M[0,t] == w[t]
        W = w[:,None]*M
        assert np.array_equal(W,W.T)
    assert (sum(P) == w[None,:]).all()
    return P

def screen(M):
    rows = M.tolist()
    n = len(rows)
    layers = [[0]]
    seen = {0}
    for L in layers:
        nxt = sorted({j for s in L for j,v in enumerate(rows[s]) if v} - seen)
        if nxt:
            seen.update(nxt)
            layers.append(nxt)
    if len(seen) != n:
        return 'disconnected', None, None
    d = len(layers)-1
    B,C = [],[]
    for h,L in enumerate(layers):
        prev = layers[h-1] if h else []
        nxt = layers[h+1] if h<d else []
        for s in L:
            row = rows[s]
            counts = tuple(sum(row[j] for j in group) for group in (prev,L,nxt))
            if s == L[0]:
                ref = counts
            elif counts != ref:
                return 'non-DR', d, (h,L[0],ref,s,counts)
        if h < d:
            B.append(ref[2])
        if h:
            C.append(ref[0])
    return 'DR', d, (tuple(B),tuple(C))

priority = {(4,), (5,), (2,4), (2,5), (3,4), (3,5), (4,5)}
total = 0
for m,expected in [(9,1159),(4,511),(5,2047),(6,8191)]:
    P = orbital_matrices(m)
    stats = Counter()
    survivors = defaultdict(list)
    for r in range(1, (3 if m==9 else len(P)-1)+1):
        for U in combinations(range(1,len(P)),r):
            M = P[U[0]].copy()
            for t in U[1:]:
                M += P[t]
            status,d,cert = screen(M)
            stats[status,d] += 1
            if status=='DR' and d>=5:
                survivors[cert].append(U)
            if m==9 and U in priority:
                print("priority",U,status,"diameter",d,
                      "certificate (shell,state,triple,state,triple) or array",cert)
    assert sum(stats.values()) == expected
    total += expected
    print("m",m,"tested",expected,"disconnected",stats['disconnected',None])
    for status in ('non-DR','DR'):
        print(status,"by diameter",sorted((d,v) for (s,d),v in stats.items() if s==status))
    print("distinct DR arrays at diameter >=5:",len(survivors))
    for array,unions in survivors.items():
        print("array",array,"number of unions",len(unions),"representative",unions[0])
print("total tested",total)
```
