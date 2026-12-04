```python
import numpy as np
from itertools import combinations

def digits(n, d):
    return ((np.asarray(n)[..., None] // (3 ** np.arange(d))) % 3).astype(np.int16)

def kernel(P):
    n = len(P)
    A = np.vstack((np.ones(n, dtype=np.int16), P.T)).copy()
    piv = []
    for j in range(n):
        i = len(piv)
        nz = np.flatnonzero(A[i:, j])
        if not len(nz):
            continue
        t = i + nz[0]
        A[[i, t]] = A[[t, i]]
        A[i] = A[i] * A[i, j] % 3
        v = A[:, j].copy()
        v[i] = 0
        A = (A - v[:, None] * A[i]) % 3
        piv.append(j)
    free = sorted(set(range(n)) - set(piv))
    B = np.zeros((len(free), n), dtype=np.int16)
    B[:, free] = np.eye(len(free), dtype=np.int16)
    B[:, piv] = -A[:len(piv), free].T % 3
    return free, B

def all_counts(w, d):
    # Exact Fourier transform in Z[t]/(t^2+t+1).
    a = w.copy()
    b = np.zeros_like(w)
    for j in range(d):
        shape = (-1, 3, 3**j)
        x, y, z = np.moveaxis(a.reshape(shape), 1, 0)
        X, Y, Z = np.moveaxis(b.reshape(shape), 1, 0)
        a = np.stack((x+y+z, x-Y+Z-z, x+Y-y-Z), axis=1).ravel()
        b = np.stack((X+Y+Z, X+y-Y-z, X-y+z-Z), axis=1).ravel()
    c = w.sum() + 2*a - b
    assert np.all(c % 3 == 0)
    return c // 3

def indexed_dp(P, h, single):
    G = np.column_stack((P, h))
    r = G.shape[1]
    a = np.zeros((22,) + (3,)*r, dtype=np.int64)
    a[(0,)*(r+1)] = 1
    for i, g in enumerate(G):
        for _ in range(1 if i == single else 2):
            a[1:] += np.roll(a[:-1], tuple(g), axis=tuple(range(1, r+1)))
    return int(a[(21,) + (0,)*r])

def test(name, P, primary):
    P = np.asarray(P, dtype=np.int16)
    n = len(P)
    assert all(np.any((P[i]+P[j]+P[k]) % 3) for i,j,k in combinations(range(n),3))
    free, B = kernel(P)
    d = len(B)
    assert d == 11
    V = digits(np.arange(3**d), d)
    U = V @ B % 3
    ix = np.flatnonzero(U.sum(axis=1) == 21)
    T = U[ix]
    weights = np.left_shift(np.int64(1), (T == 1).sum(axis=1))
    neg = ((-V % 3) @ (3**np.arange(d)))
    proj = np.arange(len(V)) <= neg
    assert proj.sum() == 88574
    minima = []
    for single in [primary] + [i for i in range(n) if i != primary]:
        ok = T[:,single] <= 1
        w = np.zeros(3**d, dtype=np.int64)
        w[ix[ok]] = weights[ok] >> (T[ok,single] == 1).astype(np.int64)
        C = all_counts(w, d)
        assert np.array_equal(C, C[neg]) and C[0] == w.sum()
        low = int(C.min())
        minima.append((single, low))
        if single == primary or low == 0:
            f = int(np.argmin(C))
            h = np.zeros(n, dtype=np.int16)
            h[free] = V[f]
            replay = indexed_dp(P, h, single)
            assert replay == low
            print(name, "single", single, "retained", int(ok.sum()),
                  "zero-height N", int(C[0]), "min N", low,
                  "minimizing projective classes incl zero", int(np.count_nonzero((C==low)&proj)),
                  "uncovered", int(np.count_nonzero((C==0)&proj)),
                  "min heights", ''.join(map(str,h)), "indexed replay", replay)
    print(name, "minimum by singleton in site order", [v for i,v in sorted(minima)], flush=True)

I = np.eye(5, dtype=np.int16)
P = [np.zeros(5, dtype=np.int16), *I, *(I[i]+I[j] for i,j in combinations(range(5),2)), I[0]+I[1]+I[2]]
test("Boolean-weight seed", P, 16)

# F_27 = F_3[t]/(t^3-t-1); encode a+b*t+c*t^2 by a+3*b+9*c.
# Tr(a+b*t+c*t^2)=2c; reduce t^3=t+1 and t^4=t^2+t.
P = []
for a,b,c in digits(np.arange(27),3):
    if 2*c % 3 not in (0,1):
        continue
    P.append([a,b,c,(a*a+2*b*c)%3,(2*a*b+2*b*c+c*c)%3,(b*b+2*a*c+c*c)%3])
test("Trace-parabola seed", P, 0)
```
