```python
from math import isqrt
from collections import Counter
import numpy as np
from sympy import primerange, primitive_root, factorint

K = 64
tot = Counter()
miss = Counter()
example = None
hardest = None
for p0 in primerange(11, 4*(K-2)**2 + 1):
    p = int(p0)
    n = p-1
    s = 1 + 2*isqrt(p)
    k = min(K, s+2)
    h = int(primitive_root(p))
    log = np.empty(p, dtype=np.int32)
    exp = np.empty(n, dtype=np.int32)
    x = 1
    for i in range(n):
        log[x] = i
        exp[i] = x
        x = x*h % p
    inv = np.zeros(p, dtype=np.int32)
    inv[1:] = exp[(-log[1:]) % n]
    # There are only two starting parities for a staircase displacement.
    X = (np.arange(k)+1)//2
    Y = np.arange(k)//2
    q = np.unique(np.concatenate([
        (Y[i+2:]-Y[i]) * inv[X[i+2:]-X[i]] % p for i in (0,1)
    ]))
    assert q.size <= k-2
    unit = np.ones(n, dtype=bool)
    for d in factorint(n):
        unit[::int(d)] = False
    units = np.flatnonzero(unit).astype(np.int32)
    tot["primes"] += 1
    tot["primitive_roots"] += len(units)

    # u is the inverse of the exponent of g relative to h. A circular
    # gap > s-2 leaves room for the run of s-2 allowed nonaxis slopes.
    L = np.sort((units[:,None] * log[q]) % n, axis=1)
    gap = np.maximum(np.max(np.diff(L, axis=1), axis=1), n+L[:,0]-L[:,-1])
    U = units[gap <= s-2]
    tot["standard_frame"] += len(units)-len(U)
    I,J = np.triu_indices(k, 1)
    for u in U:
        g = int(exp[pow(int(u), -1, n)])
        D = [(1,0),(0,1)] + [(1,pow(g,j,p)) for j in range(s-2)]
        dx,dy = np.array(D, dtype=np.int64).T
        accepted = np.zeros(p+1, dtype=bool)
        accepted[dy[dx==1]] = True
        accepted[p] = True
        ok = False
        for ei in range(4):
            for fi in range(4):
                if ei == fi or (ei,fi) == (0,1):
                    continue
                E,F = D[ei],D[fi]
                den = (F[0]*dy-F[1]*dx) % p
                num = (E[1]*dx-E[0]*dy) % p
                m = (den != 0) & (num != 0)
                transformed = num[m]*inv[den[m]] % p
                assert len(transformed) == s-2
                good = np.ones(p, dtype=bool)
                good[0] = False
                good[(transformed[:,None]*inv[q]) % p] = False
                if not good.any():
                    continue
                a = int(good.argmax())
                xx = (X*E[0]+Y*a*F[0]) % p
                yy = (X*E[1]+Y*a*F[1]) % p
                DX,DY = (xx[J]-xx[I]) % p, (yy[J]-yy[I]) % p
                assert np.all((DX!=0) | (DY!=0))
                sl = np.where(DX==0, p, DY*inv[DX] % p)
                assert np.array_equal(accepted[sl], J==I+1)
                # Every path edge uses a direction already present at s=4.
                assert set(sl[J==I+1]).issubset({0,p,1,g})
                tot["other_first_four_frame"] += 1
                cert = (p,g,s,k,E,F,a)
                if example is None or k > example[3]:
                    example = cert
                ok = True
                break
            if ok:
                break
        if not ok:
            miss[p] += 1
            if hardest is None or k > hardest[3]:
                hardest = (p,g,s,k)

print("Maximal direction sets tested; path prefixes cover smaller s and k:", dict(tot))
print("Primitive roots with no maximal-length staircase in the first-four frames:",
      sum(miss.values()), "largest prime:", max(miss, default=None))
print("Remaining root counts by prime:", sorted(miss.items()))
print("Nonstandard staircase certificate (p,g,s,k,E,F,a):", example)
print("A remaining case of largest target order (p,g,s,k):", hardest)
```
