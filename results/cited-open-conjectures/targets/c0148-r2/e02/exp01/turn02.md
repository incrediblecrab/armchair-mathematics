```python
from itertools import permutations, accumulate
from functools import cache
from math import comb, factorial
from collections import Counter
import numpy as np
import sympy as sp

@cache
def parts(n, cap=8):
    if n == 0:
        return ((),)
    return tuple((k,) + p for k in range(min(n, cap), 0, -1)
                 for p in parts(n-k, k))

L = parts(8)
T = len(L)
D = factorial(8)

@cache
def power_monomial(alpha, rho):
    if not rho:
        return int(not alpha)
    k = rho[0]
    return sum(power_monomial(tuple(sorted(
        (z for z in alpha[:i] + (a-k,) + alpha[i+1:] if z), reverse=True)),
        rho[1:]) for i, a in enumerate(alpha) if a >= k)

@cache
def kostka(lam, alpha):
    if not alpha:
        return int(not lam)
    total = 0
    for nu in parts(sum(lam)-alpha[-1]):
        if len(nu) > len(lam):
            continue
        p = nu + (0,)*(len(lam)-len(nu))
        if all(a >= b >= c for a,b,c in zip(lam,p,lam[1:]+(0,))):
            total += kostka(nu,alpha[:-1])
    return total

def integer_matrix(mat):
    assert all(c.is_Integer for c in mat)
    return np.array([[int(c) for c in row] for row in mat.tolist()], dtype=object)

B = sp.Matrix([[power_monomial(a,r) for r in L] for a in L])
K = sp.Matrix([[kostka(lam,a) for lam in L] for a in L])
to_power = integer_matrix(D*B.inv())
to_schur = integer_matrix(K.inv()*B)

def numerators(mu):
    # Rebuild (2.3) directly on distinct multiset words, without standardization.
    cells = [(i,j) for i in reversed(range(len(mu))) for j in range(mu[i])]
    ix = {c:k for k,c in enumerate(cells)}
    triples, desc, factors = [], [], []
    for k,(i,j) in enumerate(cells):
        w = ix.get((i-1,j),8)
        weight = 1+sum(a>j for a in mu[i+1:])
        factors.append((mu[i]-j-1,weight))
        if w != 8:
            desc.append((k,w,weight))
        triples.extend((k,ix[i,jj],w) for jj in range(j+1,mu[i]))
    A, M = len(triples), sum(i*a for i,a in enumerate(mu))
    W = 8+M
    H = np.zeros((T,A+1,M+1),dtype=object)
    for idx,alpha in enumerate(L):
        word = tuple(i for i,ct in enumerate(alpha) for _ in range(ct))
        for t in set(permutations(word)):
            p = t+(8,)
            inv = sum((p[k]>p[l])+(p[l]>p[w])-(p[k]>p[w]) for k,l,w in triples)
            maj = sum(z for k,w,z in desc if p[k]>p[w])
            H[idx,inv,maj] += 1
    R = (to_power @ H.reshape(T,-1)).reshape(T,A+1,M+1)
    ext = np.zeros((T,A+1,W+1),dtype=object)
    for i,rho in enumerate(L):
        poly = [1]
        for k in rho:
            poly = [a-b for a,b in zip([0]*k+poly,poly+[0]*k)]
        for z,c in enumerate(poly):
            ext[i,:,z:z+M+1] += c*R[i]
    N = (to_schur @ ext.reshape(T,-1)).reshape(T,A+1,W+1)
    assert not (N%D).any()
    N //= D
    rows = [[(a,b,int(row[a,b])) for a in range(A+1) for b in range(W+1)
             if row[a,b]] for row in N]
    diag = {(0,0):1}
    for arm,w in factors:
        nxt = Counter()
        for (a,b),c in diag.items():
            nxt[a,b+w] += c
            nxt[a+arm,b] -= c
        diag = {t:c for t,c in nxt.items() if c}
    assert {(a,b):c for a,b,c in rows[L.index(mu)]} == diag
    return A,W,rows

def quotient(N,A,W,h):
    p = [0]*(A+W*h+1)
    for a,b,c in N:
        p[a+b*h] += c
    for _ in range(8):
        p = list(accumulate(p))
    assert p[-8:]==[0]*8
    return p[:-8]

def diffs(xs):
    while xs:
        yield xs[0]
        xs = [b-a for a,b in zip(xs,xs[1:])]

for mu in [(4,3,1),(3,3,2)]:
    A,W,rows = numerators(mu)
    finite,boundary,gap = Counter(),Counter(),Counter()
    small_survivors = [0]*A
    small_positive = [0]*A
    for lam,N in zip(L,rows):
        if not N:
            continue
        # These 36 moment identities prove order >=8 at q=1 after u=q^h,
        # for every h, so all true coefficients past Wh+A-8 vanish.
        assert all(sum(c*a**i*b**j for a,b,c in N)==0
                   for i in range(8) for j in range(8-i))
        Q = {h:quotient(N,A,W,h) for h in range(1,A+10)}
        def get(h,d):
            return Q[h][d] if d<len(Q[h]) else 0
        for h in range(1,A+1):
            p = Q[h]
            finite["coefficients"] += len(p)
            finite["negative"] += sum(z<0 for z in p)
            small_survivors[h-1] += int(any(p))
            small_positive[h-1] += sum(z>0 for z in p)
            if min(p)<0:
                d = next(i for i,z in enumerate(p) if z<0)
                print("FINITE WITNESS",mu,lam,h,d,p[d],
                      [(a,b,c,comb(d-a-b*h+7,7)) for a,b,c in N if a+b*h<=d])
                raise AssertionError
        for v in range(W+1):
            # Also cover v=0, and all finite offsets before the interior gap.
            for s in range(A+1):
                ds = tuple(diffs([get(h,v*h+s) for h in range(A+1,A+9)]))
                boundary["polynomials"] += 1
                boundary["identically zero"] += int(not any(ds))
                boundary["negative differences"] += sum(z<0 for z in ds)
                assert min(ds)>=0,(mu,lam,v,s,ds)
            if v==W:
                continue
            grid = {(i,j):get(A+2+i+j,v*(A+2+i+j)+A+1+i)
                    for i in range(8) for j in range(8-i)}
            mixed = [sum((-1)**(i-k+j-l)*comb(i,k)*comb(j,l)*grid[k,l]
                         for k in range(i+1) for l in range(j+1))
                     for i in range(8) for j in range(8-i)]
            gap["mixed differences"] += len(mixed)
            gap["zero"] += mixed.count(0)
            gap["negative"] += sum(z<0 for z in mixed)
            assert min(mixed)>=0,(mu,lam,v,min(mixed))
        if lam==(3,2,2,1):
            print("LEFT BOUNDARY",mu,lam,"[q^0,...,q^A] for every h>A",Q[A+1][:A+1])
    print("SHAPE",mu,"A,W",A,W,"generic nonzero targets",sum(map(bool,rows)),
          "small-h coefficients over those targets",dict(finite),
          "surviving targets by h=1,...,A",small_survivors,
          "strictly positive coefficients by h",small_positive,
          "all large-h boundaries including v=0",dict(boundary),
          "interior cross-check",dict(gap),flush=True)
```
