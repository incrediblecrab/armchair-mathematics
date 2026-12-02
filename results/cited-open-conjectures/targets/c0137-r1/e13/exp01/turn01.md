```python
import ctypes.util
import importlib.util
import shutil
from math import gcd, prod
import numpy as np
import sympy as sp

print("Backends:", {m: bool(importlib.util.find_spec(m)) for m in ("flint", "cypari2", "gmpy2")},
      {m: shutil.which(m) for m in ("gp", "sage")},
      {m: ctypes.util.find_library(m) for m in ("flint", "pari", "ntl")}, flush=True)

def phi(n):
    if n == 1:
        return [-1, 1]
    N = int(sp.totient(n))
    a = [1] + [0]*N
    for d in map(int, sp.divisors(n)):
        mu = sp.mobius(n//d)
        if mu == 1:
            for i in range(N, d-1, -1):
                a[i] -= a[i-d]
        elif mu == -1:
            for i in range(d, N+1):
                a[i] += a[i-d]
    assert a[-1] == 1
    return a

def divide(f, g):
    if len(f) < len(g):
        return None
    r = f[:]
    q = [0]*(len(f)-len(g)+1)
    terms = [(i, c) for i, c in enumerate(g) if c]
    for j in reversed(range(len(q))):
        q[j] = a = r[j+len(g)-1]
        if a:
            for i, c in terms:
                r[i+j] -= a*c
    return None if any(r) else q

A, B = phi(35), phi(39)
AA, BB, AB = (np.convolve(u, v).tolist() for u, v in ((A,A), (B,B), (A,B)))

def strip(p):
    N = 24*(p-1)
    S = [a+b for a,b in zip(phi(35*p), phi(39*p), strict=True)]
    assert len(S) == N+1 and S[0] == S[-1] == sum(S) == sum(S[::2])-sum(S[1::2]) == 2

    # F = A(x^p)B(x)+B(x^p)A(x) = A(x)B(x)S. The trace of
    # |F(zeta_d)|^2 is zero exactly when Phi_d divides F.
    center = 24*(p+1)
    h = [0]*(center+1)
    for u,v,scale in ((AA,BB,1), (BB,AA,1), (AB,AB,2)):
        for i,a in enumerate(u):
            for j,b in enumerate(v):
                h[abs(p*i+j-center)] += scale*a*b

    # phi(d) >= sqrt(d/2); in this range d has at most nine distinct
    # prime divisors, giving d/phi(d) < 7.
    assert 2*N*N < prod((2,3,5,7,11,13,17,19,23,29))
    limit = 7*N
    # Using c_d(e) = sum_{k | gcd(d,e)} k*mu(d/k).
    tr = [0] + [k*(h[0]+sum(h[k::k])) for k in range(1,limit+1)]
    for r in sp.primerange(2,limit+1):
        for j in range(limit//r,0,-1):
            tr[r*j] -= tr[j]
    assert min(tr) >= 0
    R, removed = S, []
    for d in range(1,limit+1):
        if tr[d] == 0:
            g = phi(d)
            while (q := divide(R,g)) is not None:
                removed.append(d)
                R = q
    print("strip", p, "indices", (35*p,39*p), "removed", removed,
          "degree", len(R)-1, "content", gcd(*R), flush=True)
    return R

def sieve(R,p,ell,ds):
    from flint import nmod_poly
    f = nmod_poly(R,ell)
    if f.gcd(f.derivative()).degree() != 0:
        print("not squarefree:", p,ell, flush=True)
        return False
    lc, fac = f.factor()
    fs = sorted((g for g,e in fac), key=lambda g:(g.degree(),tuple(map(int,g))))
    assert all(e == 1 for g,e in fac) and int(lc) == 2
    gs = [nmod_poly(phi(d),ell) for d in ds]
    rows = [(g.degree(),int(g(0)),int(g(1)),int(g(ell-1)),
             *(int(h.resultant(g)) for h in gs)) for g in fs]
    print("mod",ell,"p",p,"rows (degree, U(0), U(1), U(-1), norms):",rows,flush=True)
    if len(fs) > 22:
        return False
    allowed = [{1,2}]*3 + [{1,pow(2,h.degree(),ell)} for h in gs]
    counts = [0]*(len(allowed)+1)
    survivors = []
    def visit(i,degree,vals):
        if i < len(rows):
            visit(i+1,degree,vals)
            row = rows[i]
            visit(i+1,degree+row[0],tuple(a*b%ell for a,b in zip(vals,row[1:])))
        elif 0 < degree < len(R)-1 and degree%2 == 0:
            counts[0] += 1
            for j,(v,ok) in enumerate(zip(vals,allowed)):
                if v not in ok:
                    break
                counts[j+1] += 1
            else:
                survivors.append(degree)
    visit(0,0,(1,)*len(allowed))
    print("counts after even degree, then each column:",counts,
          "surviving degrees:",sorted(set(survivors)),flush=True)
    return not survivors

for p,ds in ((23,[11,22]),(251,[5,10,25,50,125,250])):
    R = strip(p)
    if importlib.util.find_spec("flint"):
        for ell in (17,47,101,107):
            if sieve(R,p,ell,ds):
                break
```
