```python
from fractions import Fraction
from functools import cache
from math import comb, factorial
from time import monotonic
import numpy as np

def extend(lam, mu, e, h):
    s = lam[0] + e
    return (tuple(range(s+h, s, -1)) + (s, s-1) + lam[2:],
            tuple(range(s+h-2, s-2, -1)) + mu)

def binary_count(lam, mu):
    # A binary filling is determined by the intermediate strict partition.
    lo = mu + (0,) * (len(lam)-len(mu))
    @cache
    def rec(r, prev):
        if r == len(lam):
            return 1
        return sum(rec(r+1, x) for x in
                   range(lo[r], min(lam[r], max(0, prev-1))+1))
    return rec(0, lam[0]+1)

def core_tables(lam, mu, N):
    cells = [(r, c) for r, v in enumerate(lam)
             for c in range(r + (mu[r] if r < len(mu) else 0), r+v)]
    idx = {p:i for i,p in enumerate(cells)}
    seen = {cells[0]}
    for _ in cells:
        seen |= {p for p in cells if any(q in seen for q in
                 ((p[0]-1,p[1]), (p[0]+1,p[1]), (p[0],p[1]-1), (p[0],p[1]+1)))}
    assert len(seen) == len(cells)
    ideals = [0]
    for i,(r,c) in enumerate(cells):
        req = sum(1 << idx[p] for p in ((r-1,c),(r,c-1)) if p in idx)
        ideals += [m | (1 << i) for m in ideals if m & req == req]
    ideals.sort()
    U = 1 << idx[0,lam[0]-1]
    V = 1 << idx[1,lam[0]-1]
    levels = [ideals, [m for m in ideals if m & U], [m for m in ideals if m & V]]
    assert all(m & U for m in levels[2])
    ix = [{m:i for i,m in enumerate(level)} for level in levels]
    edges = []
    for level, ids in zip(levels, ix):
        E = []
        for j in range(len(cells)):
            bit = 1 << j
            src = [m for m in level if not m & bit and m | bit in ids]
            if src:
                E.append((np.array([ids[m] for m in src]),
                          np.array([ids[m | bit] for m in src])))
        edges.append(E)
    takeU = [ix[0][m] for m in levels[1]]
    takeV = [ix[1][m] for m in levels[2]]

    # Three alphabet segments: U must be present after i+1 letters,
    # V after another j-i letters, then there are t-1-j letters left.
    a = np.zeros(len(ideals), object)
    a[0] = 1
    A = np.empty((N,len(takeU)), object)
    for i in range(N):
        for src,dst in edges[0]:
            a[dst] += a[src]
        A[i] = a[takeU]
    L = []
    for d in range(N):
        L.append(A[:,takeV].copy())
        A = A[:-1]
        for src,dst in edges[1]:
            A[:,dst] += A[:,src]
    b = np.zeros(len(takeV), object)
    b[-1] = 1
    B = np.empty((N,len(b)), object)
    for r in range(N):
        B[r] = b
        for src,dst in reversed(edges[2]):
            b[src] += b[dst]
    return L,B

def coefficients(values, n):
    # The extra filling count at n+1 checks the degree/interpolation.
    dif = values[:]
    c = []
    while dif:
        c.append(dif[0])
        dif = [b-a for a,b in zip(dif,dif[1:])]
    assert c.pop() == 0 and len(c) == n+1 and c[0] == 0 and c[-1] > 0
    assert all(x > 0 for x in c[1:])
    p = [c[n]]
    scale = 1
    for k in range(n-1,-1,-1):
        scale *= k+1
        p = [scale*c[k]-k*p[0]] + [x-k*y for x,y in zip(p,p[1:])] + [p[-1]]
    assert sum(p) == factorial(n) and p[0] == 0
    slope = sum((Fraction((-1)**(k-1)*c[k], k) for k in range(1,n+1)), Fraction())
    assert slope == Fraction(p[1], scale)
    return c,p,slope

arms = sorted({(e,h) for e in (2,3,6,12,24) for h in (2,3,6,12,24)}
              | {(2,48),(48,2),(4,40),(40,4),(16,32),(32,16)})
cores = [
    ((5,4,2,1),(2,)),
    ((7,6,4,3,1),(5,3,1)),
    ((8,7,6,4,3,1),(6,3,2)),
    ((9,8,6,5,3,2,1),(6,4,3,1)),
    ((9,8,7,5,4,2,1),(7,5,3,2)),
    ((10,9,7,6,5,3,1),(7,5,4,2,1)),
    ((8,7,5,4,2,1),(5,4,2)),
    ((6,5,4,2,1),(4,2)),
]

def experiment(lam,mu):
    m = sum(lam)-sum(mu)
    deg = {(e,h):m+2*(e+h) for e,h in arms}
    N = max(deg.values())+1
    L,B = core_tables(lam,mu,N)
    lower = np.tril_indices(N,-1)
    w = np.ones((N,N), object)
    w[lower] = 0
    weights = {}
    hs = {h for _,h in arms}
    for h in range(1,max(hs)+1):
        # Adjoint of the northward (reversed-inequality) transfer.
        w = w.cumsum(0).cumsum(1)
        w[lower] = 0
        if h in hs:
            weights[h] = w
    vals = {key:[0] for key in arms}
    for t in range(1,N+1):
        u,v = np.triu_indices(t)
        f = np.zeros((t,t), object)
        # Fillings after the first east column, conditioned on its pair.
        for d in range(t):
            i = np.arange(t-d)
            f[i,i+d] = (L[d][:t-d] * B[t-1-d-i]).sum(axis=1)
        active = {}
        for e,h in arms:
            if t <= deg[e,h]+1:
                active.setdefault(e,[]).append(h)
        below = np.tril_indices(t,-1)
        for e in range(2,max(active)+1):
            if e in active:
                # Penultimate column (u,z), last (v,w): sum over z<=w, w>=v.
                turn = f.cumsum(1)[:,::-1].cumsum(1)[:,::-1][u,v]
                for h in active[e]:
                    vals[e,h].append(int(turn @ weights[h][u,v]))
            if e < max(active):
                f = f.cumsum(0).cumsum(1)
                f[below] = 0
    slopes = {}
    neg = []
    ncoeff = 0
    for key in arms:
        la,mu2 = extend(lam,mu,*key)
        n = deg[key]
        assert sum(la)-sum(mu2) == n and binary_count(la,mu2) == vals[key][2]
        c,p,slope = coefficients(vals[key],n)
        slopes[key] = slope
        ncoeff += n
        bad = [(k,Fraction(x,factorial(n))) for k,x in enumerate(p) if x < 0]
        if bad:
            neg.append((la,mu2,bad,c))
    best = min(slopes,key=slopes.get)
    monotone_violations = sum(slopes[e,h] < slopes[f,g] for e,h in arms for f,g in arms
                              if (e == f and h < g) or (h == g and e < f))
    print("CORE",lam,mu,"cases",len(arms),"nonconstant_coeffs",ncoeff,
          "negative_cases",len(neg),"slope_increases_on_lengthening",monotone_violations,
          "min",best,slopes[best],
          "samples",[(k,str(slopes[k])) for k in ((2,48),(48,2),(24,24))],flush=True)
    for witness in neg:
        print("NEGATIVE: lambda,mu,negative coefficients,c[0..n] =",witness,flush=True)
    return ncoeff, len(neg), (slopes[best],lam,mu,best)

start = monotonic()
tot = count = neg = 0
best = None
for lam,mu in cores:
    nc,ng,item = experiment(lam,mu)
    tot += nc
    count += len(arms)
    neg += ng
    best = item if best is None else min(best,item)
    if ng or monotonic()-start > 210:
        break
print("TOTAL cases",count,"nonconstant_coefficients",tot,"negative_cases",neg,
      "least_slope/core/arms",best,"seconds",round(monotonic()-start,1),flush=True)
```
