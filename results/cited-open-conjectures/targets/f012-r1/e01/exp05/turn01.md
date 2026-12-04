```python
from collections import Counter, defaultdict
from itertools import product
from math import comb, factorial, prod
import numpy as np
import sympy as sp

def arr(xs):
    return np.array(list(xs), dtype=object)

def mul(a, b):
    return np.convolve(a, b)

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for j in range(lo, n + 1):
        for rest in partitions(n - j, j):
            yield (j,) + rest

def kernels(n, r):
    d = 2*r + 2
    group = factorial(n) * 6**n
    base = arr((-1)**i * comb(2*r, i) for i in range(2*r + 1))
    # Sum det(I-R^a x) over a=1,...,5: 5+2x+5x^2.
    short = [mul(base, arr(v)) for v in [(1,-2,1), (5,2,5)]]
    det = {}
    for ell in range(1, n+1):
        for a in range(2):
            v = arr([0] * (ell*d+1))
            v[::ell] = short[a]
            det[ell,a] = v
    out = defaultdict(lambda: arr([0] * (n*d+2)))
    for p in partitions(n):
        c = len(p)
        z = prod(ell**b * factorial(b) for ell,b in Counter(p).items())
        weight = factorial(n)//z * 6**(n-c)
        for mask in product(range(2), repeat=c):
            v = arr([1,-1])
            for ell,a in zip(p,mask):
                v = mul(v, det[ell,a])
            out[c-sum(mask),sum(mask)] += weight*v
    return group, out

def counts(k,r,ident):
    if k < 0:
        return 0
    if not ident:
        return comb(k+2*r,2*r)
    d = 2*r+2
    return sum(a*comb(k-i+d,d) for i,a in enumerate((1,4,1)) if k >= i)

def calc(n,r):
    group, K = kernels(n,r)
    d = 2*r+2
    D = n*d
    M = D+2
    iddet = arr((-1)**i*comb(D+1,i) for i in range(D+2))
    As, Is = [], []
    for q in range(1,n+4):
        I,J = [arr(counts(k,r,a)+(q-1)*counts(k-r,r,a)
                   for k in range(M+1)) for a in (True,False)]
        H = mul(iddet, I**n)[:M+1]
        A = arr([0]*(M+1))
        for (i,j),v in K.items():
            A += mul(v, I**i * J**j)[:M+1]
        assert all(x % group == 0 for x in A)
        A = A//group
        degree = D-(2*r if q == 1 else r)
        assert H[degree] > 0 and not any(H[degree+1:]) and not any(A[degree+1:])
        assert sum(H) == factorial(D)//factorial(d)**n * (6*q)**n
        As.append(A)
        Is.append(H)
    return As,Is

def diffs(v):
    ds = []
    while v:
        ds.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return ds

qvar = sp.symbols("q")
def poly(ds):
    return sp.Poly(sum(sp.Rational(a,factorial(j)) *
                       prod(qvar-1-i for i in range(j))
                       for j,a in enumerate(ds) if a),qvar)

for n in range(2,6):
    checked = 0
    negative_diffs = 0
    zero_polys = 0
    roots = []
    for r in range(4,11):
        As, Is = calc(n,r)
        D = n*(2*r+2)
        for m in range(D+1):
            a = diffs([int(v[m]) for v in As])
            h = diffs([int(v[m]) for v in Is])
            assert not any(a[n+1:]) and not any(h[n+1:])
            a,h = a[:n+1],h[:n+1]
            if (n,r) == (2,4) and m in (13,14,15,16):
                print("n=2 r=4 m=",m,"average:",sp.factor(poly(a).as_expr()),
                      "identity:",sp.factor(poly(h).as_expr()),flush=True)
            if not any(a):
                zero_polys += 1
                if any(h):
                    roots.append((r,m,"identically zero average",h))
                continue
            checked += 1
            if min(a) >= 0:
                # Newton basis binom(q-1,j) is strictly positive for q >= n+1.
                qs = [q for q in range(2,n+1) if As[q-1][m] == 0]
            else:
                negative_diffs += 1
                qs = [int(x) for x in poly(a).ground_roots()
                      if x.is_Integer and x >= 2]
            for q in qs:
                H = sum(v*comb(q-1,j) for j,v in enumerate(h) if j<=q-1)
                if H > 0:
                    roots.append((r,m,q,H))
    print("n",n,"r=4..10; nonzero average polynomials",checked,
          "identically zero",zero_polys,"with a negative Newton coefficient",
          negative_diffs,"candidate roots",roots,flush=True)
```
