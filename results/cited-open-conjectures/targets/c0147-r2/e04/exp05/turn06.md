```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import comb, factorial, prod
import numpy as np
from sympy import ZZ
from sympy.polys.rings import ring

Z, q = ring("q", ZZ)

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((a,)+b for a in range(min(n,cap),0,-1)
                 for b in parts(n-a,a))

@cache
def chi(lam,rho):
    if not rho:
        return int(not lam)
    r = rho[0]
    L = len(lam)
    beads = tuple(x+L-1-i for i,x in enumerate(lam))
    ans = 0
    for i,x in enumerate(beads):
        y = x-r
        if y < 0 or y in beads:
            continue
        moved = sorted(beads[:i]+(y,)+beads[i+1:],reverse=True)
        nu = tuple(v for j,b in enumerate(moved) if (v := b-L+1+j))
        ans += (-1)**sum(y<b<x for b in beads)*chi(nu,rho[1:])
    return ans

def dominates(a,b):
    return all(x>=y for x,y in zip(accumulate(a+(0,)*len(b)),
                                    accumulate(b+(0,)*len(a))))

def gram_target(mu,lam,k):
    # Independent full-size computation from (1.1),(2.1), without Pieri.
    n = sum(mu)
    shapes = parts(n,n)
    T = [a for a in shapes if dominates(a,mu)]
    assert lam not in T
    ix = T.index(mu)
    nf = factorial(n)
    M = (k-1)*n
    # Pack the polynomial entries of the inverse Schur Gram matrix at an
    # integer base. Each signed coefficient is bounded by k^n (n!)^2,
    # by the character formula and sum_rho 1/z_rho = 1.
    bits = (2*k**n*nf**2).bit_length()
    base = 1<<bits
    A = {r:sum(base**(r*i) for i in range(k)) for r in range(1,n+1)}
    weights = []
    for rho in shapes:
        z = prod(r**h*factorial(h) for r,h in Counter(rho).items())
        weights.append(nf//z*prod(A[r] for r in rho))
    X = np.array([[chi(a,rho) for rho in shapes] for a in T+[lam]],dtype=object)
    packed = (X*np.array(weights,dtype=object)) @ X[:-1].T
    B = np.empty((M+1,len(T)+1,len(T)),dtype=object)
    for i,j in np.ndindex(packed.shape):
        v,rem = divmod(packed[i,j],nf)
        assert not rem
        for d in range(M+1):
            c = v % base
            if 2*c >= base:
                c -= base
            B[d,i,j] = c
            v = (v-c)//base
        assert v == 0
    assert np.array_equal(B[0,:-1],np.eye(len(T),dtype=object))
    assert np.array_equal(B,B[::-1])

    us = [row-j+k*(1+sum(s>=j for s in mu[i+1:]))
          for i,row in enumerate(mu) for j in range(1,row+1)]
    diag = prod(1-q**u for u in us)
    N = sum(us)
    # J is polynomial; inversion of (2.1) fixes monic P_mu, so (1.1)
    # gives a degree bound N for every unnormalized Schur coefficient.
    # B[T,T] w = diag e_mu by triangularity and orthogonality.
    ws, C = [], []
    for d in range(N+1):
        v = np.zeros(len(T),dtype=object)
        v[ix] = int(diag.get((d,),0))
        for s in range(1,min(d,M)+1):
            v -= B[s,:-1] @ ws[d-s]
        ws.append(v)
        C.append(sum(B[s,-1] @ ws[d-s] for s in range(min(d,M)+1)))
    P = Z.from_dict({(d,):int(c) for d,c in enumerate(C) if c})
    return P.exquo((1-q)**n), len(T), N-n

@cache
def br(i):
    assert i >= 1
    return Z.from_dict({(j,):1 for j in range(i)})

def branch_target(tau,m,k):
    # Specialized generic corner products from the HHL computation.
    w, R = tau[0], k*m
    v = {j:R-j+k*sum(row>=j for row in tau) for j in range(1,w+1)}
    if w == 3:
        den = br(k+1)
        h = q*br(k-1)**2*br(k)**3*br(1+2*k)
        corners = {3:h*(1+q**k)*br(k+3), 2:h*(1+q)**2*br(1+2*k)}
        extra = q*br(k-1)*br(k)**2*br(k+1)*(1+q**(k+1))*br(1+2*k)
    else:
        den = Z.one
        h = br(k-1)*br(k)**4*br(1+2*k)*br(2+3*k)
        u = 1+q**(1+k)+q**(2+2*k)
        corners = {
            4:h*(1+q**k)*br(1+3*k)*br(2+k)**2*(1+q**(2+k)),
            3:h*q*br(k-1)*(1+q**k)*br(1+2*k)*br(3+k)*u,
            2:h*q*br(k-1)*(1+q)**2*br(1+2*k)**2*u,
        }
        extra = br(k)**3*br(k+1)**3*(1+q**(k+1))*br(1+2*k)**2*br(2+3*k)*u
    out = sum(a*prod(br(v[s]+int(s==j)) for s in v) for j,a in corners.items())
    if m == w-1:
        out -= den*br(k)*extra*prod(br(x) for x in v.values())
    out *= q**(m*comb(k,2)-k+1)*prod(br(r) for r in range(2,R-w))
    return out.exquo(den)

for tau,sigma,m,k in [
    ((3,2),(2,1,1),4,3),
    ((4,3,2),(3,3,2),4,3),
    ((3,2),(2,1,1),3,2),
    ((3,2),(2,1,1),2,2),
    ((3,2),(2,1,1),2,3),
    ((4,3,2),(3,3,2),3,2),
    ((4,3,2),(3,3,2),3,3),
]:
    mu,lam = (k*m-1,)+tau,(m,)*k+sigma
    F,size,D = gram_target(mu,lam,k)
    predicted = branch_target(tau,m,k)
    assert predicted == F, (mu,lam,k,F-predicted)
    lo,hi = min(x[0] for x in F), max(x[0] for x in F)
    assert lo+hi == D
    a = [int(F.get((d,),0)) for d in range(lo,hi+1)]
    assert a == a[::-1]
    print("full Gram == short-tail polynomial:",mu,lam,"k",k,
          "dual block",size,"support",(lo,hi),"minimum",min(a),
          "central",int(F.get((D//2,),0)),"at q=1",sum(a),flush=True)
```
