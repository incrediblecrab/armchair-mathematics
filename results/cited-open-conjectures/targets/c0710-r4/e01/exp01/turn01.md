```python
from itertools import combinations, product, islice
from math import gcd, prod, isqrt
from collections import defaultdict
from bisect import bisect_right
import numpy as np
from sympy import factorint

P = (5, 7, 11, 13, 17, 19, 23)
Ds = {d for d in range(2, 3001) if gcd(d, 6) == 1}
Ds.update(prod(c) for k in range(1, 5) for c in combinations(P, k))
Ds.update(prod(P[:k]) for k in (5, 6))
Ds.add(37043160 // 24)
for p in P:
    d = p*p
    while d <= 120000:
        Ds.add(d)
        d *= p

def benchmark(m):
    b = 3*m - 1 - m%2
    return 1 + (b*b - 1)//24

def search(D):
    fac = sorted((int(p), int(e)) for p, e in factorint(D).items())
    k = len(fac)
    q, h, H = 24*D, 6*D, 2**(k+1)
    mods = [6] + [p**e for p, e in fac]
    reps = [(1,)] + [tuple(x for x in range(1, u//2+1) if x%p)
                      for (p, e), u in zip(fac, mods[1:])]
    classes = prod(map(len, reps))
    crt = [h//u * pow(h//u, -1, u) for u in mods]
    signs = np.array(list(product((-1, 1), repeat=k+1)), dtype=np.int64).T
    assert sum(c*max(row) for c, row in zip(crt, reps)) < 2**63
    curv = 3*(D-4**k)  # second forward difference of L-B
    assert curv > 0
    best = [None]*H
    seen = 0
    it = product(*reps)
    while batch := list(islice(it, 512)):
        seen += len(batch)
        R = ((np.asarray(batch, dtype=np.int64)*crt) @ signs) % h
        R.sort(axis=1)
        E = np.concatenate((R, R+h), axis=1)
        R2 = R*R
        for j in range(1, H+1):
            end = E[:, j-1:j-1+H]
            b = 3*j - 1 - j%2
            t0 = int(j < 5)
            if D >= 3*4**k:
                # The forward difference at 0 exceeds 3(D-3*4^k)/2.
                t = t0
                tmax = t
            else:
                delta0 = (curv + end)//2 - H*b//4
                t = np.maximum(t0, (-delta0 + curv-1)//curv)
                tmax = int(t.max())
            assert ((2+tmax)*h)**2 < 2**63 and (b+3*H*tmax)**2 < 2**63
            gap = ((end+h*t)**2-R2)//q - ((b+3*H*t)**2-1)//24
            ix = int(gap.argmin())
            row, i = divmod(ix, H)
            g = int(gap[row, i])
            if best[j-1] is None or g < best[j-1][0]:
                tt = t if isinstance(t, int) else int(t[row, i])
                m, r, z = j+tt*H, int(R[row, i]), int(end[row, i])+tt*h
                assert (z*z-r*r)%q == 0
                assert 1+(z*z-r*r)//q-benchmark(m) == g
                best[j-1] = (g, m, r, z)
    assert seen == classes
    return k, all(e == 1 for p, e in fac), classes, H, best

def certificate(D, witness):
    g, m, r, z = witness
    q, h, a = 24*D, 6*D, r*r
    N = benchmark(m)-1
    roots = [x for x in range(1, h) if (x*x-a)%q == 0]
    def count_to(x):
        t, u = divmod(x, h)
        return t*len(roots) + bisect_right(roots, u)
    x = isqrt(1+24*(N-1))
    base = 2*(x//6) + int(x%6 >= 1) + int(x%6 >= 5)
    cand = count_to(isqrt(a+q*(N-1))) - count_to(r-1)
    assert base == m-1 and cand >= m
    print("COUNTEREXAMPLE", dict(N=N, q=q, a=a, Q_candidate=cand,
          Q_benchmark=base, first_root=r, mth_root=z, gap=g), flush=True)

groups = defaultdict(list)
special = {5, 35, 385, 5005, 85085, 1616615, 37043160//24}
for D in sorted(Ds):
    k, sf, classes, H, best = search(D)
    w = min(best)
    groups[(k, sf)].append((D, classes, classes*H*H, w))
    if D == 5:
        print("q=120 minima by j:", [v[0] for v in best], flush=True)
    if D in special:
        print("D, classes, (min_gap,m,first_root,last_root):",
              D, classes, w, flush=True)
    if w[0] < 0:
        certificate(D, w)
        break
else:
    rows = sum(groups.values(), [])
    print("TOTAL moduli, unit square classes, infinite quadratics:",
          len(rows), sum(v[1] for v in rows), sum(v[2] for v in rows))
    for key, vs in sorted(groups.items()):
        g, d, w = min((v[3][0], v[0], v[3]) for v in vs)
        print("(omega,squarefree), moduli, classes, min_gap, witness_D, witness, tied_moduli:",
              key, len(vs), sum(v[1] for v in vs), g, d, w,
              sum(v[3][0] == 0 for v in vs))
```
