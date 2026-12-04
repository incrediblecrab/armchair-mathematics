```python
from functools import cache
from collections import Counter
from itertools import accumulate
from math import factorial, prod
import numpy as np
import sympy as sp

def partitions(n, top):
    if n == 0:
        yield ()
    for r in range(min(n, top), 0, -1):
        for tail in partitions(n-r, r):
            yield (r,) + tail

@cache
def remove_hook(shape, r):
    # Beta numbers: moving one bead down by r removes a rim hook.
    m = len(shape)
    beta = tuple(a+m-1-i for i,a in enumerate(shape))
    out = []
    for i,b in enumerate(beta):
        t = b-r
        if t < 0 or t in beta:
            continue
        moved = sorted(beta[:i]+(t,)+beta[i+1:], reverse=True)
        nu = tuple(x for j,c in enumerate(moved) if (x := c-m+1+j))
        out.append((nu, (-1)**sum(t < c < b for c in beta)))
    return tuple(out)

@cache
def character(shape, rho):
    if not rho:
        return int(not shape)
    return sum(sign*character(nu, rho[1:]) for nu,sign in remove_hook(shape,rho[0]))

def direct(k):
    mu = (2*k+1,k+2,k-1,2)
    lam = (3,)*3 + (2,)*(k-1) + (1,)*(2*k-3)
    n = sum(mu)
    assert sum(lam) == n
    rho = list(partitions(n,n))
    prefix = list(accumulate(mu)) + [n]*n
    ideal = [s for s in rho if all(b <= prefix[j] for j,b in enumerate(accumulate(s)))]
    assert ideal[0] == mu and lam in ideal
    C = np.array([[character(s,r) for r in rho] for s in ideal], dtype=object)
    fact = factorial(n)
    W = np.array([fact//prod(j**h*factorial(h) for j,h in Counter(r).items())
                  for r in rho], dtype=object)

    # In the Schur basis, the degree-zero part of the Gram matrix is I.
    assert np.array_equal((C*W) @ C.T, fact*np.eye(len(ideal),dtype=object))
    exps = [r-j+k*(1+sum(s>=j for s in mu[i+1:]))
            for i,r in enumerate(mu) for j in range(1,r+1)]
    D = sum(e-1 for e in exps)
    top = [1]
    for e in exps:
        tmp = [0]*(len(top)+e-1)
        for i,c in enumerate(top):
            for j in range(e):
                tmp[i+j] += c
        top = tmp

    # Equation (2.1), with its Hall factor z_rho split off.
    gram = []
    for r in rho:
        g = [1]+[0]*D
        for a in r:
            for d in range(D,a-1,-1):
                g[d] -= g[d-a]
            for d in range(k*a,D+1):
                g[d] += g[d-k*a]
        gram.append(g)
    gram = np.array(gram, dtype=object).T.copy()
    Y = np.zeros((D+1,len(rho)), dtype=object)
    idx = ideal.index(lam)
    F = []
    for d in range(D+1):
        # x gives the degree-d Schur coefficients of normalized J.
        # Its top entry is fixed by (1.1); the lower entries follow
        # from orthogonality to every s_sigma strictly below mu.
        tail = (gram[1:d+1] * Y[:d][::-1]).sum(axis=0) if d else Y[0].copy()
        lower = -(C[1:] @ (W*tail))
        assert not any(lower % fact)
        x = np.empty(len(ideal), dtype=object)
        x[0] = top[d]
        x[1:] = lower//fact
        Y[d] = x @ C
        F.append(int(x[idx]))
    assert F == F[::-1]
    nz = [d for d,c in enumerate(F) if c]
    print("direct (2.1),(1.1): k, mu, lambda, ideal size, D:",k,mu,lam,len(ideal),D)
    print("support, positive and negative counts:",(min(nz),max(nz)),
          sum(c>0 for c in F),sum(c<0 for c in F))
    print("F(1), middle:",sum(F),F[D//2],flush=True)

    if k == 3:
        q = sp.symbols("q")
        P = sp.Poly.from_list(F[::-1], q, domain=sp.ZZ)
        v = min(nz)
        R = P.exquo(sp.Poly(q**v,q))
        fac = []
        for j in range(1,2*D+1):
            f = sp.Poly(sp.cyclotomic_poly(j,q),q)
            h = 0
            while f.degree() <= R.degree() and R.rem(f).is_zero:
                R = R.exquo(f)
                h += 1
            if h:
                fac.append((j,h))
        a = R.all_coeffs()[::-1]
        print("F = q^v * product(Phi_j^h) * R; v,(j,h):",v,fac)
        print("R degree, reciprocal, lower half incl. middle:",
              R.degree(),a==a[::-1],a[:len(a)//2+1])
        assert (sum(F),F[D//2]) == (5056566829056,209903680538)
    if k == 4:
        assert (sum(F),F[D//2]) == (1440096525098680320,42353168079176411)
    character.cache_clear()
    remove_hook.cache_clear()

direct(3)
direct(4)
```
