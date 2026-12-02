```python
from itertools import combinations, product
from math import prod
from collections import Counter
import numpy as np

def verify(q):
    def tuples(k):
        return np.array(list(product(range(q), repeat=k)), dtype=np.int32).reshape(q**k, k)

    def gauss(n, k):
        return prod(q**n-q**i for i in range(k)) // prod(q**k-q**i for i in range(k))

    X = tuples(4)
    a, b, c, d = X.T
    squares = {i*i % q for i in range(1, q)}
    S = set(range(q)) - {-u % q for u in squares}
    det = (a*d-b*c) % q
    masks = np.array([np.isin((d-a*c-b*b) % q, sorted(S)),
                      np.isin(det, sorted(squares)), np.isin(det, sorted(squares | {0}))])
    names = ("bent", "det squares", "det squares or zero")
    powers = q**np.arange(3, -1, -1, dtype=np.int32)

    def affine_dim(points):
        if not len(points):
            return -1
        Y = (points[1:]-points[0]) % q
        r = 0
        for j in range(4):
            nz = np.flatnonzero(Y[r:, j])
            if len(nz):
                i = r + nz[0]
                Y[[r, i]] = Y[[i, r]]
                mult = Y[r+1:, j] * pow(int(Y[r, j]), -1, q) % q
                Y[r+1:] = (Y[r+1:] - mult[:, None]*Y[r]) % q
                r += 1
        return r

    # Count chains in a nonspanning trace, without using any classification
    # of quadratic forms. Only the rank-three case needs individual secants.
    def local(points, dim):
        n = len(points)
        f = {(): 1}
        if dim >= 0:
            f[(1,)] = n
        if dim == 1:
            f[(2,)] = 1
            f[(1,2)] = n
        if dim == 2:
            lines = {}
            for i, j in combinations(range(n), 2):
                v = (points[j]-points[i]) % q
                k = np.flatnonzero(v)[0]
                v = v * pow(int(v[k]), -1, q) % q
                offset = (points[i] - points[i, k]*v) % q
                key = (int(v @ powers), int(offset @ powers))
                lines.setdefault(key, set()).update((i,j))
            f[(2,)] = len(lines)
            f[(1,2)] = sum(map(len, lines.values()))
            f.update({T+(3,): v for T,v in list(f.items())})
        return f

    flags = [{(): 1, (1,): int(mask.sum())} for mask in masks]
    profiles = [[Counter() for _ in range(4)] for _ in masks]
    for k in (1,2,3):
        nc = q**(4-k)
        for f in flags:
            for T,v in list(f.items()):
                extensions = (nc*gauss(4,k) if not T else
                              gauss(5-T[-1], k+1-T[-1]))
                f[T+(k+1,)] = v*extensions

        for piv in combinations(range(4), k):
            free = tuple(j for j in range(4) if j not in piv)
            slots = [(i,j) for i in range(k) for j in range(4-k) if piv[i]<free[j]]
            pc, fc = X[:, list(piv)], X[:, list(free)]
            for values in product(range(q), repeat=len(slots)):
                coeff = np.zeros((k,4-k), dtype=np.int32)
                for pos,v in zip(slots,values):
                    coeff[pos] = v
                lab = ((fc-pc@coeff) % q) @ powers[k:]
                ids = np.argsort(lab, kind="stable").reshape(nc,q**k)
                for t,mask in enumerate(masks):
                    hits = mask[ids]
                    counts = hits.sum(axis=1)
                    if k == 1:
                        for n in (0,1):
                            freq = int((counts==n).sum())
                            profiles[t][k][(n-1,n)] += freq
                            flags[t][(2,)] -= freq
                            flags[t][(1,2)] -= n*freq
                        continue
                    for u in np.flatnonzero(counts <= q**(k-1)):
                        pts = X[ids[u,hits[u]]]
                        dim = affine_dim(pts)
                        if dim == k:
                            continue
                        profiles[t][k][(dim,len(pts))] += 1
                        for T,v in local(pts,dim).items():
                            flags[t][T+(k+1,)] -= v

    for t,(name,f) in enumerate(zip(names,flags)):
        assert affine_dim(X[masks[t]]) == 4
        def H(x):
            Q = [(-1)**j*sum(x**i for i in range(j+1)) for j in range(6)]
            ans = 0
            for T,v in f.items():
                ranks = (0,)+T
                g = 5-ranks[-1]
                ans += v*prod(-Q[b-a] for a,b in zip(ranks,ranks[1:]))*((-x)**g-Q[g])
            return ans
        A,C,h1 = (H(x) for x in (0,-1,1))
        B,r = divmod(h1-16*A-C,4)
        assert not r
        e = q*q+1
        iso = (q+1)**2
        D = q*(q*q-1)//2
        if name == "bent":
            expected = [(q*q*(q*q-1)//2, q**4*(q+1)//2 + (81 if q==3 else 0)),
                        (0,q*q*(q+1))]
        elif q >= 5:
            z = int(t==2)
            weak = iso*(q-1)//2
            expected = [(iso*((q-1)**2//2+(1-z)*(2*q-1))+(1-z)*D*q*q,
                         z*D*q*q + ((1-z)*D*(q-1)//2*(q*q+q) if q==5 else 0)),
                        ((1-z)*(2*(q+1)+weak),
                         z*weak + ((1-z)*(q-1)*weak if q==5 else 0))]
        else:
            expected = None
        if expected is not None:
            (e1,s1),(e2,l2) = expected
            assert profiles[t][1] == Counter({(-1,0):e1, (0,1):s1})
            assert profiles[t][2] == Counter({(-1,0):e2, (1,q):l2})
            assert not profiles[t][3]
        print(q, name, "flats", [f[(i,)] for i in range(1,5)],
              "nonspanning 2-/3-spaces by (trace dimension, size)",
              [dict(v) for v in profiles[t][2:]],
              "gamma", (A,B,C), "B^2-4AC", B*B-4*A*C, "B^2-8AC", B*B-8*A*C,
              flush=True)

for q in (3,5,7):
    verify(q)
```
