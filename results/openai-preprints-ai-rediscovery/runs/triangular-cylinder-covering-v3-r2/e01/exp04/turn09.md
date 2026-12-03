```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, isqrt, sqrt
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Certify a lower bound uniform in every mesh and every direction, using
# integer Bernstein control vectors. Then try to improve the certificate.
start = monotonic()

@lru_cache(None)
def tri(n, zero):
    out = []
    for i in range(n+1):
        for j in range(n+1-i):
            x = [i,j,n-i-j]
            x.insert(zero,0)
            out.append(tuple(x))
    return out

@lru_cache(None)
def transitions(n, zero):
    old = {x:i for i,x in enumerate(tri(n-1,zero))}
    new = tri(n,zero)
    out = []
    for j in range(4):
        rows = [i for i,x in enumerate(new) if x[j]]
        idx = [old[tuple(t-(k==j) for k,t in enumerate(new[i]))] for i in rows]
        out.append(tuple(np.asarray(v,dtype=int) for v in
                         (rows,idx,[new[i][j] for i in rows])))
    return out

def up(a,n,zero,ax,divide):
    x = np.moveaxis(a,ax,0)
    y = np.zeros((len(tri(n,zero)),)+x.shape[1:],dtype=x.dtype)
    for rows,idx,weights in transitions(n,zero):
        if len(rows):
            y[rows] += weights.reshape((-1,)+(1,)*(x.ndim-1))*x[idx]
    if divide:
        y /= n
    return np.moveaxis(y,0,ax)

@lru_cache(None)
def basis(q):
    counts = Counter(tuple(sorted((i,j,k,q-i-j-k))) for i in range(q+1)
                     for j in range(q+1-i) for k in range(q+1-i-j))
    keys = sorted(counts)
    index = {x:i for i,x in enumerate(keys)}
    parts = [np.array([[index[tuple(sorted(a+b for a,b in zip(x,y)))]
                        for y in tri(q-k,1)] for x in tri(k,0)]) for k in range(q+1)]
    return [counts[x] for x in keys],parts

def integral_controls(q,lookup,exact):
    # Mixed blossom evaluated on k copies of A and q-k copies of B.
    # Integrating along the chord gives every k the same factor 1/(q+1).
    g = 0
    for k,idx in enumerate(basis(q)[1]):
        p = lookup[idx]
        for n in range(k+1,q+1):
            p = up(p,n,0,0,not exact)
        for n in range(q-k+1,q+1):
            p = up(p,n,1,1,not exact)
        if exact:
            g += p*(factorial(k)*factorial(q-k))
        else:
            g += p/(q+1)
    return g

def certify(q,N,w):
    # Python arbitrary-precision integers. After forming (A-B)*g and
    # elevating to bidegree (N,N), the common denominator is exactly the
    # one below (not necessarily reduced).
    w = list(map(int,w))
    g = integral_controls(q,np.array(w,dtype=object),True)
    g0,g1 = up(g,q+1,0,0,False),up(g,q+1,1,1,False)
    sq = 0
    for j in range(4):
        y = np.zeros((len(tri(q+1,0)),len(tri(q+1,1))),dtype=object)
        for ax,z,v,sign in [(0,0,g1,1),(1,1,g0,-1)]:
            rows,idx,weights = transitions(q+1,z)[j]
            if len(rows):
                np.moveaxis(y,ax,0)[rows] += (sign*weights[:,None])*np.moveaxis(v,ax,0)[idx]
        for n in range(q+2,N+1):
            y = up(up(y,n,0,0,False),n,1,1,False)
        sq += y*y
    den = 10000*(q+1)*factorial(N)**2
    ij = np.unravel_index(np.argmax(sq),sq.shape)
    mx = int(sq[ij])
    scale = min(F(1),F(isqrt((2*den**2*10**14)//mx),10**7))
    assert mx*scale.numerator**2 <= 2*(den*scale.denominator)**2
    counts = basis(q)[0]
    ratio = scale*F(2*sum(a*b for a,b in zip(counts,w)),30000*sum(counts))
    print("EXACT degree, elevation, number of vector controls:",q,N,sq.size)
    print("max squared norm before scaling, rounded UP:",
          F(-((-mx*10**9)//den**2),10**9),"at",tri(N,0)[ij[0]],tri(N,1)[ij[1]])
    print("certified multiplier:",scale,"certified mass / half-shadow:",ratio,
          "decimal:",float(ratio),flush=True)

w10 = [339,679,99,967,0,4079,0,0,32700,45010,39942,1403,29270,0,22930,
       15816,0,0,31372,10134,15180,0,9509]
certify(10,22,w10)

# Higher-degree search: only form norm-supporting inequalities at violated
# controls. Degree elevation separates into one matrix on each face.
q,N = 18,34
counts = basis(q)[0]
prob = np.array(counts)/sum(counts)
h = len(counts)
G = np.ascontiguousarray(integral_controls(q,np.eye(h),False))
R = len(tri(q,0))
Em = np.eye(R)
for n in range(q+1,N):
    Em = up(Em,n,0,0,True)
E = up(Em,N,0,0,True)
def weighted_elevation(z):
    C = np.zeros((4,len(E),R))
    for j,(rows,idx,weights) in enumerate(transitions(N,z)):
        if len(rows):
            C[j,rows] = weights[:,None]*Em[idx]/N
    return C
EA,EB = weighted_elevation(0),weighted_elevation(1)
cuts = []
bestmass = -1
rng = np.random.default_rng(20261203)
for step in range(70):
    r = linprog(-prob,A_ub=np.asarray(cuts) if cuts else None,
                b_ub=np.full(len(cuts),sqrt(2)) if cuts else None,
                bounds=(0,16),method="highs")
    if not r.success:
        print("proposal LP stopped:",r.message,flush=True)
        break
    g = G@r.x
    left,right = E@g,g@E.T
    Y = np.stack([EA[j]@right-left@EB[j].T for j in range(4)])
    norm = np.sqrt((Y*Y).sum(axis=0))
    factor = min(1,sqrt(2)/norm.max())
    candidate = factor*r.x
    if prob@candidate > bestmass:
        bestmass,best = prob@candidate,candidate.copy()
    if norm.max()<sqrt(2)+1e-7 or monotonic()-start>175:
        break
    flat = norm.ravel()
    bad = np.flatnonzero(flat>sqrt(2)+1e-8)
    top = np.argpartition(flat,-100)[-100:]
    sel = np.unique(np.r_[top[flat[top]>sqrt(2)+1e-8],
                          rng.choice(bad,min(100,len(bad)),replace=False)])
    new = []
    for ids in np.array_split(sel,max(1,(len(sel)+23)//24)):
        a,b = np.unravel_index(ids,norm.shape)
        v = Y[:,a,b]/norm[a,b]
        alpha = np.einsum("jm,jmr->mr",v,EA[:,a,:])
        beta = np.einsum("jm,jmr->mr",v,EB[:,b,:])
        kernel = alpha[:,:,None]*E[b,None,:]-E[a,:,None]*beta[:,None,:]
        rows = kernel.reshape(len(a),-1)@G.reshape(-1,h)
        assert np.max(np.abs(rows@r.x-norm[a,b]))<1e-8
        new.extend(rows)
    cuts.extend(np.unique(np.round(new,13),axis=0))
w = np.floor(10000*(1-2e-6)*best).astype(int).tolist()
print("proposal rounds:",step,"coefficients in sorted partition order:",w,flush=True)
certify(q,N,w)
```
