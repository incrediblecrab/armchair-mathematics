```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import ceil, floor, lcm

import numpy as np
import sympy as sp
from scipy.optimize import linprog

def hive(M):
    n = 4*M
    sites = [(i,j) for i in range(n+1) for j in range(n+1-i)]
    interior = [p for p in sites if min(*p, n-sum(p)) > 0]
    index = {p:k for k,p in enumerate(interior)}

    def boundary(lam, mu, nu):
        rep = lambda seq: [v for v in seq for _ in range(M)]
        h = dict.fromkeys(sites, 0)
        for k,(a,c) in enumerate(zip(rep(lam), rep(nu)), 1):
            h[k,0] = h[k-1,0]+a
            h[0,k] = h[0,k-1]+c
        end = h[0,n]
        for k,b in enumerate(rep(mu), 1):
            h[n-k,k] = h[n-k+1,k-1]+b
        assert h[0,n] == end
        return h

    U = boundary((3,2,1,0), (6,3,3,0), (6,5,4,3))
    W = boundary((0,0,0,0), (-2,-1,-1,0), (-1,-1,-1,-1))
    A, u, w = [], [], []
    for (a,b),(c,d) in [((1,0),(0,1)), ((0,1),(-1,1)), ((-1,1),(-1,0))]:
        for i,j in sites:
            quad = [(i+a,j+b),(i+c,j+d),(i,j),(i+a+c,j+b+d)]
            if not all(p in U for p in quad):
                continue
            row = [0]*len(interior)
            for p,s in zip(quad,(1,1,-1,-1)):
                if p in index:
                    row[index[p]] += s
            A.append(row)
            u.append(sum(s*U[p] for p,s in zip(quad,(1,1,-1,-1))))
            w.append(sum(s*W[p] for p,s in zip(quad,(1,1,-1,-1))))
    assert len(A) == 3*n*(n-1)//2
    return interior, *(np.array(v,dtype=int) for v in (A,u,w))

def reconstruct(v):
    f = [Fraction(float(x)).limit_denominator(100000) for x in v]
    d = lcm(*(x.denominator for x in f))
    return np.array([int(x*d) for x in f], dtype=object), d

def minimum(A,b,c):
    # Floating point only proposes witnesses. Verify primal feasibility,
    # dual feasibility, and matching objectives in exact integer arithmetic.
    r = linprog(c, A_ub=-A, b_ub=b, bounds=(None,None), method="highs")
    assert r.success, r.message
    x, dx = reconstruct(r.x)
    y, dy = reconstruct(-r.ineqlin.marginals)
    Ae, be, ce = (v.astype(object) for v in (A,b,c))
    assert np.all(Ae@x + be*dx >= 0)
    assert np.all(y >= 0) and np.array_equal(Ae.T@y, ce*dy)
    assert (ce@x)*dy == -(be@y)*dx
    return Fraction(int(ce@x),dx), x, dx

for M in (1,2):
    sites,A,u,w = hive(M)
    k = len(sites)
    eye = np.eye(k,dtype=int)
    _,h,den = minimum(A,u,np.zeros(k,dtype=int))
    assert den == 1
    h = np.array(h,dtype=int)
    for j,e in enumerate(eye):
        assert minimum(A,u,e)[0] == -minimum(A,u,-e)[0] == h[j]
    s = A@h+u
    B,b = A[s==0],w[s==0]
    pos = np.flatnonzero(s>0)
    minima = {i:minimum(B,b,A[i])[0]+int(w[i]) for i in pos}
    threshold = max([1]+[ceil(-v/int(s[i])) for i,v in minima.items()])

    fixed = [i for i in range(len(b)) if int(b[i])-minimum(B,b,-B[i])[0] == 0]
    eq = sp.Matrix(np.column_stack((B[fixed],-b[fixed])).tolist())
    R,piv = eq.rref()
    assert k not in piv
    free = [j for j in range(k) if j not in piv]
    ranges = [range(ceil(minimum(B,b,eye[j])[0]),
                    floor(-minimum(B,b,-eye[j])[0])+1) for j in free]
    points = []
    for z in product(*ranges):
        x = [0]*k
        for j,v in zip(free,z):
            x[j] = v
        for i,j in enumerate(piv):
            x[j] = R[i,k]-sum(R[i,g]*x[g] for g in free)
        if any(sp.denom(v)!=1 for v in x):
            continue
        x = np.array(x,dtype=int)
        if np.all(B@x+b >= 0):
            points.append((z,x))
    print("M =",M,"h interior =",tuple(map(int,h)))
    print("positive-row (leading slack, exact minimum on Q): multiplicity",
          sorted(Counter((int(s[i]),str(v)) for i,v in minima.items()).items()))
    print("threshold =",threshold,"free sites =",[sites[j] for j in free])
    print("integer points of Q in free coordinates =", [z for z,x in points])
    print("L_t(M) below threshold =",
          [(t,sum(bool(np.all(t*s+A@x+w>=0)) for z,x in points))
           for t in range(1,threshold)], "tail count =",len(points),flush=True)
```
