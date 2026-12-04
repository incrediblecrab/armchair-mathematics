```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import numpy as np
import sympy as sp

# Check the actual GLOBAL invariant system: an orbit sum restricts to a
# monomial on Q iff that whole G-orbit meets Q in exactly one lattice point.
def act(y, a, c):
    u,z,v,k = y                       # k = w-v/2
    return (c*u, c*z, a*c*v, a*(k + ((1-c)//2)*v))

G = list(product((1,-1), repeat=2))

def orbit(y):
    return {act(y,a,c) for a,c in G}

@lru_cache(None)
def quads(n):
    return np.array(list(combinations(range(n),4)), dtype=np.int64)

def facet_equations(V):
    S = V[quads(len(V))]
    A,B,C = (S[:,j]-S[:,0] for j in (1,2,3))
    def minor(i,j,k):
        return (A[:,i]*(B[:,j]*C[:,k]-B[:,k]*C[:,j])
                -A[:,j]*(B[:,i]*C[:,k]-B[:,k]*C[:,i])
                +A[:,k]*(B[:,i]*C[:,j]-B[:,j]*C[:,i]))
    N = np.column_stack((minor(1,2,3),-minor(0,2,3),
                         minor(0,1,3),-minor(0,1,2)))
    d = (N*S[:,0]).sum(axis=1)
    if not np.any(d):
        return None
    good = d != 0
    N,d = N[good]*np.sign(d[good,None]),np.abs(d[good])
    good = (N@V.T <= d[:,None]).all(axis=1)
    F = np.column_stack((N[good],d[good]))
    return np.unique(F//np.gcd.reduce(abs(F),axis=1)[:,None],axis=0)

def mask(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

def check(I,b,p,q,J,n,axial):
    seeds = [(1,i,0,0) for i in I] + [(0,b,0,n),(p,J,1,(q-1)//2)]
    if axial:
        seeds.append((0,1,0,0))
    V = np.array(sorted(set.union(*(orbit(y) for y in seeds))),dtype=np.int64)
    F = facet_equations(V)
    if F is None:
        return None
    X = np.array(list(product(*(range(lo,hi+1)
                              for lo,hi in zip(V.min(axis=0),V.max(axis=0))))),
                 dtype=np.int64)
    slack = F[:,4,None]-F[:,:4]@X.T
    keep = (slack>=0).all(axis=0)
    X,slack = X[keep],slack[:,keep]
    idx = {tuple(y):i for i,y in enumerate(X)}
    orbs = {sum(1<<idx[t] for t in orbit(y)) for y in idx}

    full = (1<<len(X))-1
    faces = {full}
    for f in map(mask,slack==0):
        faces |= {s&f for s in faces}
    faces.discard(0)
    dims, hist, missing = {},Counter(),set()
    for s in sorted(faces,key=int.bit_count):
        dim = 1+max((d for t,d in dims.items() if t&s==t),default=-1)
        dims[s] = dim
        hist[dim] += 1
        if not any((o&s).bit_count()==1 for o in orbs):
            missing.add(s)
    assert dims[full]==4
    expected = {mask(X[:,2]==v) for v in (1,-1)}
    assert missing == expected and all(dims[s]==1 for s in missing)
    lengths = [s.bit_count()-1 for s in missing]
    ell = int(np.gcd.reduce([2*p,2*abs(J),abs(q)]))
    assert lengths == [ell,ell] and ell%2==1
    return hist,ell

totals, lengths, full, skipped = Counter(), Counter(), 0, 0
for n in (1,2,4):
    for I,b,p,J,q in product(((0,),(0,1),(-2,3)),(0,2),(0,1),(-3,0,1),
                             sorted({-1,1,2*n-1})):
        for axial in ((False,True) if b==0 else (False,)):
            val = check(I,b,p,q,J,n,axial)
            if val is None:
                skipped += 1
                continue
            full += 1
            hist,ell = val
            totals.update(hist)
            lengths[ell] += 2
print("Global orbit-sum check: full / rank-deficient:",full,skipped)
print("All nonempty faces by dimension:",sorted(totals.items()))
print("Faces without a singleton global-orbit intersection: exactly v=+1,-1;",
      "edge counts by lattice length:",sorted(lengths.items()))

# Exact closed calculation for the zero-boundary subfamily I=(0,1),
# b=p=J=0, no axial tip, q=2|s|.  This is the free sum of a unimodular
# 2D cross-polytope A in (u,z) and a hexagon B in (v,w).
# At v=j in mB the interval has 2nm-(2n-q)|j|+1 lattice points.
t,n,q = sp.symbols("t n q")
S0 = 1/(1-t)
S1 = t/(1-t)**2
S2 = t*(1+t)/(1-t)**3
EB = (2*n+q)*S2 + (q+2)*S1 + S0
shell = 1+4*S1                      # shell j of A has 4j points for j>0
fixed = (shell*EB, shell*S0, 2*n*S1+S0, (1+t**2)/((1-t)*(1-t**2)))
den = ((1-t)**5,(1-t)*(1-t**2)**2,(1+t)*(1-t**2)**2,(1+t)*(1-t**2)**2)
tr = [sp.factor(D*E) for D,E in zip(den,fixed)]
print("Full numerator traces, in order 1,h,g,hg:",list(map(str,tr)))
for a,c in G:
    L = sp.factor((tr[0]+a*tr[1]+c*tr[2]+a*c*tr[3])/4)
    print("character",(a,c),"multiplicity series:",L)
```
