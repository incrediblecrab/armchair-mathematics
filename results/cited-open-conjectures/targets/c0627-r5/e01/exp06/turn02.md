```python
from itertools import product
from functools import lru_cache
from collections import Counter
from math import comb, factorial, prod
import numpy as np

# For q=t*m, multiplying all the selected counts in a mod-m witness by t
# gives a mod-q witness. Rounded tetrahedral capacities have total at least
# 10*m-12+ceil(7/t), so testing exactly 10*m-11 suffices for every t.
def tetra(m):
    D = 2*m-1
    P = np.indices((m,)*3, dtype=np.int16).reshape(3,-1).T
    X = np.column_stack(((-P.sum(axis=1)) % m, P))
    J = X.sum(axis=1)//m
    v = np.gcd.reduce(np.column_stack((P, np.full(len(P),m))),axis=1)
    strata = [np.flatnonzero(v == 2**i) for i in range(m.bit_length()-1)]
    sizes = np.array([len(s) for s in strata])
    Y = (P[:,None,:]-P[None,:,:]) % m
    diff = (Y[:,:,0]*m+Y[:,:,1])*m+Y[:,:,2]
    groups = [[] for _ in range(D+1)]
    for d in product(range(m), repeat=4):
        if sum(d)<=D:
            groups[sum(d)].append(d)
    cs = [[d for d in g if d==tuple(sorted(d))] for g in groups]
    def orb(x):
        return 24//prod(factorial(n) for n in Counter(x).values())
    @lru_cache(None)
    def table(d):
        ok = (X <= m-1-np.array(d)).all(axis=1)
        return tuple(np.flatnonzero(ok & (J==h)) for h in range(4))
    cstats = {}
    for g in cs:
        for c in g:
            C = table(c)
            cstats[c] = np.array([[np.count_nonzero(v[C[h]]==2**i)
                                   for i in range(len(strata))] for h in (1,2,3)])
    # Precompute the small matrix for each possible third-layer deficit sum.
    mats = [np.array([cstats[c] for c in g]) for g in cs]
    weights = [np.array([orb(c) for c in g]) for g in cs]
    canonical = ordered = unresolved = 0
    worst = m**3
    examples = []
    for sa in range(D+1):
        for a in cs[sa]:
            A = table(a)
            for sb in range(D-sa+1):
                sc = D-sa-sb
                if not cs[sc]:
                    continue
                for b in groups[sb]:
                    ab = tuple(zip(a,b))
                    if ab!=tuple(sorted(ab)):
                        continue
                    B = table(b)
                    U = np.zeros((3,m**3),bool)
                    for h in (1,2,3):
                        for i in range(4):
                            j = 5-h-i
                            if 0<=j<=3:
                                U[h-1,diff[np.ix_(A[i],B[j])]] = True
                    us = np.stack([U[:,s].sum(axis=1) for s in strata],axis=1)
                    # M and negation preserve each additive-order stratum.
                    lb = (us + mats[sc] - sizes).clip(min=0).sum(axis=2).max(axis=1)
                    canonical += len(lb)
                    w = orb(ab)*weights[sc]
                    ordered += int(w.sum())
                    unresolved += int(w[lb==0].sum())
                    worst = min(worst,int(lb.min()))
                    if len(examples)<4:
                        for i in np.flatnonzero(lb==0)[:4-len(examples)]:
                            examples.append((a,b,cs[sc][i]))
    assert ordered == sum((-1)**i*comb(12,i)*comb(D-i*m+11,11)
                          for i in range(D//m+1))
    print("tetra coarse modulus",m,"trimmed total",10*m-11,"canonical",canonical,
          "ordered",ordered,"unresolved by order strata",unresolved,
          "min_best_LB",worst,"unresolved deficit examples",examples,flush=True)

# Small denominator for the odd cubes: examine exactly which rounded lengths
# suffice, rather than assuming rounding preserves the original threshold.
def cube3():
    m = 3
    vertices = list(product((0,1), repeat=3))
    P = np.indices((m,)*3).reshape(3,-1).T
    x,y,z = P.T
    perm = np.ravel_multi_index((-(x+y)%m,-(y+z)%m,-(z+x)%m),(m,)*3)
    def bits(f):
        return int.from_bytes(np.packbits(f,bitorder="little").tobytes(),"little")
    L = [[] for _ in range(11)]
    R = [[] for _ in range(11)]
    for c in product(range(3),repeat=8):
        n = sum(c)
        if not 5<=n<=10:
            continue
        f = np.zeros((10,3,3,3),bool)
        f[0,0,0,0] = True
        for v,h in zip(vertices,c):
            for _ in range(h):
                f[1:] |= np.roll(f[:-1],v,axis=(1,2,3))
        T = f[[3,6,9]].reshape(3,-1)
        rev = np.empty_like(T)
        rev[:,perm] = T[::-1]
        L[n].append(tuple(map(bits,T)))
        R[n].append(tuple(map(bits,rev)))
    for n in range(5,11):
        A = Counter(L[n])
        B = Counter(R[n])
        bad = sum(ma*mb for (a,b,c),ma in A.items() for (d,e,f),mb in B.items()
                  if not ((a&d) or (b&e) or (c&f)))
        print("cube m=3, exact rounded length per layer",n,"profiles",len(L[n]),
              "bad ordered pairs",bad,"of",len(L[n])**2,flush=True)

tetra(4)
cube3()
tetra(8)
```
