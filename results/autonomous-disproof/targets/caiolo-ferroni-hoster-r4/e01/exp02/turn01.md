```python
from itertools import product
from math import comb
from functools import cache
import numpy as np

def binom(n, j):
    return comb(n, j) if n >= 0 else (-1)**j * comb(j-n-1, j)

def differences(A):
    for axis in range(4):
        B = np.moveaxis(A, axis, 0)
        rows = []
        while len(B):
            rows.append(B[0].copy())
            B = B[1:] - B[:-1]
        A = np.moveaxis(np.stack(rows), 0, axis)
    return A

def evaluate(C, base, axes):
    A = C
    for i, xs in enumerate(axes):
        T = np.array([[binom(x-base[i], j) for j in range(A.shape[i])]
                      for x in xs], dtype=object)
        A = np.moveaxis(np.tensordot(T, A, axes=(1, i)), 0, i)
    return A

def delta(G):
    if G.shape[-1] == 3:
        a, b, c = np.moveaxis(G, -1, 0)
        return b*b - 4*a*c
    a, b, c, d = np.moveaxis(G, -1, 0)
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def experiment(r):
    f = []
    for I in range(16):
        s = I.bit_count()
        v = 0 if not I else 2 if s == 1 else 3 if s == 2 and I != 12 else 4
        f.append({6: v+(I & 3).bit_count(), 7: min(7, v+s), 8: 2*v}[r])
    assert f[15] == r
    for I, J in product(range(16), repeat=2):
        assert f[I] <= f[I|J] and f[I]+f[J] >= f[I|J]+f[I&J]
    cap = tuple(f[1 << i] for i in range(4))
    deg = tuple(c-1 for c in cap)
    origin = (4,)*4 if r == 6 else cap
    grid = [range(a, a+d+1) for a, d in zip(origin, deg)]
    unequal = (cap[0], 31, 1009, 1000003)
    pts = list(product(*grid)) + [unequal]
    m = (r-1)//2

    @cache
    def rank(k):
        return min(f[I] + sum(k[i] for i in range(4) if not I & (1 << i))
                   for I in range(16))

    # cap[i] denotes a full block. Its rank contribution saturates there.
    flats = []
    for k in product(*(range(c+1) for c in cap)):
        h = rank(k)
        if all(k[i] == cap[i] or
               rank(k[:i]+(k[i]+1,)+k[i+1:]) > h for i in range(4)):
            flats.append((h, k))
    flats.sort()
    assert flats[0][0] == 0 and flats[-1] == (r, cap)

    @cache
    def block_weight(i, u, v):
        if u == v or v == 0:
            return 1
        if u != cap[i]:
            return comb(u, v)
        return np.array([comb(n[i], v) for n in pts], dtype=object)

    # Propositions 4.6-4.7: for each lower flat l use
    # (-1)^(d+1) Z[k,l] F_l times (1+...+x^d) for F_k.
    # At the top, eliminating F_top gives (1+...+x^(d-1)) for H_top.
    F = []
    for h, k in flats:
        P = np.zeros((m+1, len(pts)), dtype=object)
        if h == 0:
            P[0] = 1
        else:
            grouped = {}
            for (j, l), Q in zip(flats, F):
                if j == h or any(v > u for u, v in zip(k, l)):
                    continue
                d = h-j
                w = 1
                for i in range(4):
                    w = w * block_weight(i, k[i], l[i])
                if d not in grouped:
                    grouped[d] = np.zeros_like(P)
                grouped[d] += Q*w
            for d, Q in grouped.items():
                if d % 2 == 0:
                    Q = -Q
                for e in range(min(m, d-int(h == r))+1):
                    P[e:] += Q[:m+1-e]
        F.append(P)

    G = F[-1].copy()
    for j in range(m+1):
        for i in range(j):
            G[j] -= comb(r-1-2*i, j-i)*G[i]
    shape = tuple(d+1 for d in deg)
    C = differences(G[:, :-1].T.reshape(shape+(m+1,)))
    direct = tuple(G[:, -1])
    predicted = evaluate(C, origin, [[x] for x in unequal]).reshape(-1)
    assert tuple(predicted) == direct

    # Interpolate the discriminant itself in the nonnegative basis
    # product_i binom(n_i-cap_i,j_i). Its multidegree is at most 2*deg
    # for a quadratic and 4*deg for a cubic.
    mult = 2 if m == 2 else 4
    axes = [range(c, c+mult*d+1) for c, d in zip(cap, deg)]
    cube = evaluate(C, origin, axes)
    D = delta(cube)
    cert = differences(D)
    base_gamma = tuple(cube[0,0,0,0])
    gam_cert = differences(evaluate(C, origin, [range(c,c+d+1)
                                                 for c,d in zip(cap,deg)]))
    print("rank", r, "flat types", len(flats), "gamma grid", shape,
          "base", cap, "gamma(base)", base_gamma, "D(base)", D[0,0,0,0])
    print("Newton coefficients: gamma minima by coefficient",
          [gam_cert[...,j].min() for j in range(m+1)],
          "D shape", cert.shape, "negative", np.count_nonzero(cert < 0),
          "positive", np.count_nonzero(cert > 0),
          "min positive", min(x for x in cert.flat if x > 0),
          "max", cert.max())
    print("unequal", unequal, "direct gamma", direct, "D", int(delta(G[:,-1])))

    scales = [[c+i for i in (0,1,2,4,10,37,1000,10**6,10**12)]
              for c in cap]
    stress = evaluate(C, origin, scales)
    ds = delta(stress)
    print("mixed-scale tuples", ds.size, "D<=0", np.count_nonzero(ds <= 0))
    for ix in np.argwhere(ds < 0)[:1]:
        ix = tuple(ix)
        print("COUNTEREXAMPLE", r, tuple(scales[i][ix[i]] for i in range(4)),
              tuple(stress[ix]), ds[ix])
    print(flush=True)

for r in (6, 7, 8):
    experiment(r)
```
