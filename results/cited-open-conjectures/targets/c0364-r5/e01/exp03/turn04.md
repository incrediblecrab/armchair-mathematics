```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd
import numpy as np
from scipy.optimize import linprog

# Independently certify the unbounded search using integer linear algebra:
# a positive dependence between nonnegative slacks forces each to be zero.
a,b,h,r,s,t,x,y,v = np.eye(9,dtype=np.int64)
O = 0*a
u = 3*(a+b+2*h)-2*r-s-t
q,d,k,z = r-a-2*h,a+b+3*h-r,s-a,x-y+v
inner = (a+2*h,a+h,a,O,O)
rows = [(q,O,O),(h,q,O),(x,y,k-x-y),
        (d-x,z,t-d+x-z),(O,d-y-z,u-d+y+z)]
slacks = [a,b,h,q,k,r-s,s-t,t-u,u]
prior = [O,O,O]
for i,row in enumerate(rows):
    slacks.extend(row)
    slacks.extend(prior[j]-prior[j+1]-row[j+1] for j in (0,1))
    if i:
        slacks.extend(inner[i-1]+sum(rows[i-1][:j])-inner[i]-sum(row[:j+1])
                      for j in range(3))
    prior = [p+n for p,n in zip(prior,row)]

def primitive(e):
    e = tuple(map(int,e))
    g = gcd(*e) or 1
    return tuple(c//g for c in e)

E = np.array(sorted({primitive(e) for e in slacks if e.any()}))
A,B = -E[:,6:],E[:,:6]

def forced(V):
    S = set(V)
    for w in V:
        if tuple(-n for n in w) in S:
            return w,2
    for p,q in combinations(V,2):
        for i,j in ((1,1),(1,2),(2,1)):
            if primitive(-i*c-j*d for c,d in zip(p,q)) in S:
                return p,3
    # Fallback: accept a numerical proposal ONLY after verifying its
    # nonnegativity and the entire dependence over the rationals.
    L = np.asarray(V,dtype=float).T
    lp = linprog(np.zeros(len(V)), A_eq=np.vstack((L,np.ones(len(V)))),
                 b_eq=[0]*L.shape[0]+[1],bounds=(0,None),method="highs")
    assert lp.success, V
    coeff = [Fraction(float(f)).limit_denominator(10**7) for f in lp.x]
    assert min(coeff)>=0 and sum(coeff)==1
    assert all(sum(c*w[j] for c,w in zip(coeff,V))==0 for j in range(L.shape[0]))
    return next(w for c,w in zip(coeff,V) if c),sum(c>0 for c in coeff)

def egcd(a,b):
    g,r = abs(a),abs(b)
    s,S,t,T = 1,0,0,1
    while r:
        n = g//r
        g,r,s,S,t,T = r,g-n*r,S,s-n*S,T,t-n*T
    return g,(-s if a<0 else s),(-t if b<0 else t)

def restrict(T,w):
    # Unimodular column operations turn w into (gcd(w),0,...,0).
    # Deleting the first column parameterizes the entire integer kernel.
    T,w = T.copy(),list(w)
    for j in range(1,len(w)):
        if w[j]:
            a,b = w[0],w[j]
            g,s,t = egcd(a,b)
            assert s*a+t*b==g
            p,q = T[:,0].copy(),T[:,j].copy()
            T[:,0],T[:,j] = s*p+t*q,-(b//g)*p+(a//g)*q
            w[0],w[j] = g,0
    assert w[0]!=0
    return T[:,1:]

hist,relations,traces = Counter(),Counter(),Counter()
example = None
for I in combinations(np.flatnonzero(A.any(axis=1)),3):
    i,j,k0 = I
    adj = np.column_stack((np.cross(A[j],A[k0]),np.cross(A[k0],A[i]),np.cross(A[i],A[j])))
    det = int(A[i] @ adj[:,0])
    D = abs(det)
    if not D:
        continue
    hist[D] += 1
    if D==1:
        continue
    N = (1 if det>0 else -1)*(adj @ B[list(I)])
    assert np.array_equal(A[list(I)] @ N,D*B[list(I)])
    G = D*B-A@N
    T = np.eye(6,dtype=object)
    trace = []
    while ((N @ T)%D).any():
        V = sorted({primitive(e) for e in G@T if e.any()})
        w,length = forced(V)
        relations[length] += 1
        trace.append((w,length))
        T = restrict(T,w)
    traces[D,len(trace)] += 1
    if D==4:
        example = (tuple(map(int,I)),trace,(N@T).tolist())
print("bases by determinant:", sorted(hist.items()))
print("certified non-unit bases by (determinant, number of forced equalities):",
      sorted(traces.items()))
print("positive dependence lengths used:", sorted(relations.items()))
print("determinant-4 example (basis, successive kernel restrictions with dependence length,"
      " final numerator in integer kernel coordinates):",example)
```
