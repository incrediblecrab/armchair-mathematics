```python
from collections import Counter
from fractions import Fraction
import numpy as np

def sweep(m, modulus):
    q = 1 << m
    N = 4*q*q
    mask = q-1

    # Bit j is the coefficient of t^j in F_2[t]/(modulus).
    def mul(x, y):
        r = 0
        while y:
            if y & 1:
                r ^= x
            y >>= 1
            x <<= 1
            if x & q:
                x ^= modulus
        return r

    M = np.array([[mul(x, y) for y in range(q)] for x in range(q)], dtype=np.int32)
    assert all(len(set(M[x])) == q for x in range(1, q))
    tr = []
    for x in range(q):
        s, y = 0, x
        for _ in range(m):
            s ^= y
            y = mul(y, y)
        assert s in (0, 1) and y == x
        tr.append(s)
    x3 = [mul(x, mul(x, x)) for x in range(q)]
    x5 = [mul(x, mul(mul(x, x), mul(x, x))) for x in range(q)]

    # Vertex id = z*q^2 + v*q + u, with (u,v) length-two Witt coordinates.
    # (u,v)+(x,y)=(u+x,v+y+ux), so [x]=(x,0) and -[x]=(x,x^2).
    ids = np.arange(N, dtype=np.int32)
    u, v, z = ids & mask, (ids >> m) & mask, ids >> (2*m)
    moves = np.empty((q, 2, N), dtype=np.int32)
    for x in range(q):
        lo, hi = u ^ x, v ^ M[x, u]
        moves[x, 0] = (((z+1) & 3) << (2*m)) | (hi << m) | lo
        moves[x, 1] = (((z-1) & 3) << (2*m)) | ((hi ^ M[x, x]) << m) | lo
        assert np.array_equal(moves[x, 1, moves[x, 0]], ids)
    assert len(set(moves[:, :, 0].ravel())) == 2*q

    arrays, fail, reps, witnesses = Counter(), Counter(), {}, {}
    empty = 0
    for a in range(q):
        for b in range(q):
            vals = [tr[x3[x] ^ mul(a, x5[x]) ^ mul(b, x)] for x in range(q)]
            for eps in (0, 1):
                U = [x for x in range(q) if vals[x] == eps]
                if not U:
                    empty += 1
                    continue
                k = 2*len(U)
                adj = moves[U].reshape(k, N).T.copy()
                dist = np.full(N, -1, dtype=np.int16)
                dist[0] = 0
                layers = [np.array([0], dtype=np.intp)]
                while True:
                    hit = np.zeros(N, dtype=bool)
                    hit[adj[layers[-1]].ravel()] = True
                    nxt = np.flatnonzero(hit & (dist < 0))
                    if not len(nxt):
                        break
                    dist[nxt] = len(layers)
                    layers.append(nxt)
                d = len(layers)-1
                B, C = [], []
                for i, L in enumerate(layers):
                    # Every step flips z mod 2. Thus a_i=0 and outward=k-inward.
                    assert np.all((z[L] & 1) == i % 2)
                    inward = np.count_nonzero(dist[adj[L]] == i-1, axis=1)
                    mn, mx = int(inward.min()), int(inward.max())
                    if mn != mx:
                        key = (len(U), d, i)
                        fail[key] += 1
                        if key not in witnesses:
                            witnesses[key] = (a, b, eps, int(L[inward.argmin()]), mn,
                                              int(L[inward.argmax()]), mx)
                        break
                    C.append(mn)
                    B.append(k-mn)
                else:
                    assert C[0] == B[-1] == 0 and C[1] == 1
                    key = (tuple(B[:-1]), tuple(C[1:]))
                    arrays[key] += 1
                    reps.setdefault(key, (a, b, eps, U, sum(map(len, layers))))

    assert empty + sum(arrays.values()) + sum(fail.values()) == 2*q*q
    print(f"\nm={m} modulus={modulus:#x} choices={2*q*q} singleton={empty}"
          f" not_DR={sum(fail.values())} DR={sum(arrays.values())}")
    print("Failure rows: (|U|,diameter,first bad layer), count,"
          " witness=(a,b,eps,vertex_id,c_min,vertex_id,c_max)")
    for key in sorted(fail):
        print(key, fail[key], witnesses[key])

    for (B, C), n in sorted(arrays.items()):
        d, k = len(B), B[0]
        c, b = (0,)+C, B+(0,)
        diag = [k-b[i]-c[i] for i in range(d+1)]

        # Continuant for det(tI-L), L the tridiagonal layer matrix.
        # All roots are integers: each inverse character pair of steps
        # contributes 2, 0 or -2 to the character eigenvalue.
        def det(t):
            prev, cur = 1, t-diag[0]
            for i in range(1, d+1):
                prev, cur = cur, (t-diag[i])*cur-b[i-1]*c[i]*prev
            return cur

        roots = [t for t in range(k, -k-1, -1) if det(t) == 0]
        assert len(roots) == d+1 and roots[0] == k
        theta = roots[1]
        ucos = [Fraction(1), Fraction(theta, k)]
        for i in range(1, d):
            ucos.append(((theta-diag[i])*ucos[i]-c[i]*ucos[i-1])/b[i])
        assert (theta-diag[d])*ucos[d] == c[d]*ucos[d-1]
        S = [(1-y)/(1-ucos[1]) for y in ucos]
        T = {i: i*i/S[i] for i in range(1, d+1)}
        assert all(S[i] > 0 for i in T)
        print(f"DR count={n} rep(a,b,eps,U,component_order)={reps[B,C]}"
              f" B={B} C={C} theta1={theta}")
        print("  eligible scores:", [(i, str(T[i])) for i in range(d//2+1, d+1)])
        drops, margins = [], []
        for i in range(d//2+1, d-1):
            if T[i] > T[i+2]:
                drops.append(i)
            p, r = (i*i*S[e]-e*e*S[i] for e in (d-1, d))
            margins.append((i, str(p), str(r)))
            if p > 0 and r > 0:
                print("  COUNTEREXAMPLE:", m, reps[B,C], "i=", i,
                      "roots=", roots, "S=", list(map(str, S)), "margins=", p, r)
        print("  two-step drops:", drops, "endpoint margins:", margins)

sweep(3, 0b1011)
sweep(5, 0b100101)
```
