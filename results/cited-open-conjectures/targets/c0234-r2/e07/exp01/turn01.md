```python
import numpy as np
from collections import Counter

# 2 = omega, 3 = omega+1; addition is XOR.
M = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
bar = (0,1,3,2)  # also inversion on nonzero elements

def certify(a):
    c = a + tuple(bar[x] for x in reversed(a)) + (1,)
    n, k = len(c), 2*len(c)-4
    w = [1]
    for x in c[:-1]:
        w.append(bar[M[x][w[-1]]])
    h = bar[M[c[-1]][M[w[-1]][w[0]]]]
    increments = w + [M[h if j % 2 == 0 else bar[h]][x] for j,x in enumerate(w)]
    assert all(increments)

    L, R = [0]*(k+1), [0]*(k+1)
    V = []
    for j,x in enumerate(increments):
        A, B = (L,R) if j % 2 == 0 else (R,L)
        A[0] ^= x
        for i in range(2,k+1):
            rhs = M[R[0]][L[i-2]] if i % 4 >= 2 else M[L[0]][R[i-2]]
            A[i] = B[i] ^ rhs
            if i == 2 and j % 2 == 0:
                L[1] = L[2]
        V.append(tuple(A))
    assert not any(L) and not any(R), (n,a,"nonzero final edge")
    for j in range(2*n):
        p, r = V[j], V[(j+1) % (2*n)]
        if j % 2:
            p, r = r, p
        assert p[1] == p[2] and r[1] == 0
        assert all((p[i]^r[i]) == (M[r[0]][p[i-2]] if i%4 >= 2 else M[p[0]][r[i-2]])
                   for i in range(2,k+1)), (n,a,j,"nonedge")
        assert V[j][0] != V[j-2][0], (n,a,j,"cyclic backtrack")
    for dim in (k-1,k):
        assert all(len({v[:dim+1] for v in V[s::2]}) == n for s in (0,1))
    return ''.join(map(str,w)), h

def search(n):
    m = (n-1)//2
    total = tested = hits = 0
    best = None
    hist = Counter()
    for start in range(0,3**m,65536):
        ids = np.arange(start,min(start+65536,3**m),dtype=np.uint32)
        total += ids.size
        digits = []
        odd = np.zeros(ids.size,dtype=bool)
        for _ in range(m):
            d = 1 + ids % 3
            digits.append(d)
            odd ^= d != 1
            ids = ids // 3
        a = [d[odd] for d in reversed(digits)]
        size = a[0].size
        tested += size
        if not size:
            continue

        # Bit j encodes the coefficient for j matched edges, i.e. z^(n-2j).
        # Pack paths [1,i] and [2,i] into the low and high 16 bits.
        # Each path has two bit planes for the basis (1,omega).
        X = np.ones(size,dtype=np.uint32)       # i=0: (1,0) for the two paths
        Y = np.zeros_like(X)
        U = np.full_like(X,1+(1<<16))           # i=1: (1,1)
        V = np.zeros_like(X)
        for d in a + [v ^ (v >> 1) for v in reversed(a)]:
            s = np.uint32(0) - (d & 1)
            t = np.uint32(0) - (d >> 1)
            lo = (s & X) ^ (t & Y)
            hi = (t & X) ^ ((s ^ t) & Y)
            X,Y,U,V = U,V,U ^ (lo << 1),V ^ (hi << 1)

        # Closing edge has weight 1: add t*P[2,n-1] to P[1,n],
        # where t marks the number of matched edges.
        q0 = (U & 65535) ^ ((X >> 16) << 1)
        q1 = (V & 65535) ^ ((Y >> 16) << 1)
        assert not np.any(q1), "reflection/Frobenius coefficient check failed"
        for idx in np.flatnonzero(q0 == 1):
            half = tuple(int(d[idx]) for d in a)
            w,h = certify(half)
            nonunits = sum(x != 1 for x in half)
            hist[nonunits] += 1
            hits += 1
            candidate = (nonunits, ''.join(map(str,half)), w, h)
            if best is None or candidate < best:
                best = candidate
    assert total == 3**m and tested == (3**m-(-1)**m)//2
    print(f"n={n} k={2*n-5},{2*n-4} total={total} parity_retained={tested} "
          f"Q_hits_and_circuits_verified={hits} by_nonunits={dict(sorted(hist.items()))} "
          f"best=(nonunits,half,first_n_increments,h):{best}", flush=True)

for n in (21,25,27,29):
    search(n)
```
