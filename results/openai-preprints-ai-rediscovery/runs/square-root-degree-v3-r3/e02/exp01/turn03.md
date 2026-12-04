```python
from math import comb
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog

V = set()
for i in range(0,65536,1024):
    x = 1-2*((np.arange(i,i+1024)[:,None]>>np.arange(16))&1)
    w = np.array([[(-1)**((j&k).bit_count()) for j in range(16)] for k in range(16)])
    c = x @ w
    for v in c[(c[:,[7,11,13,14,15]]==0).all(axis=1)]:
        V.add(tuple(int(v[idx].sum())//8 for idx in [[0],[1,2,4,8],[3,5,6,9,10,12]]))
V = np.array(sorted(V))
print("points", V.tolist())
from scipy.spatial import ConvexHull
import sympy as sp
facets = set()
for ix in ConvexHull(V).simplices:
    a,b,c = V[ix]
    u = np.cross(b-a,c-a)
    u //= np.gcd.reduce(abs(u))
    if (V@u > a@u).any(): u = -u
    facets.add((*u,int(a@u)))
print("facets", sorted(facets))

# Dual in polynomial coordinates: unknowns are shell means, linear
# combinations of binomial-coefficient basis polynomials on t=0,...,8.
cols = [(j,s) for j,d in enumerate([5,3,1]) for s in range(d+1)]
K = np.array([[[comb(t,s) if j==h else 0 for j,s in cols] for h in range(3)] for t in range(9)])
mass = np.array([comb(8,t)/512 for t in range(9)])
bal = mass @ K[:,0,:]
A = mass @ K[:,1,:]
B = (mass*(8-2*np.arange(9))) @ K[:,0,:]
facets = sorted(facets)
G, b, names = [],[],[]
for t in range(9):
    for *u,h in facets:
        G.append(u@K[t])
        b.append(h)
        names.append((t,tuple(u),h))
for r in [Q(25,16),Q(14,9),Q(3,2),Q(8,5),Q(1),Q(2)]:
    sol = linprog(-(float(r)*A+B),A_eq=[bal],b_eq=[0], A_ub=G,b_ub=b,
                  bounds=(None,None),method="highs")
    nz = [(name, Q(-v).limit_denominator(10**6)) for name,v in zip(names,sol.ineqlin.marginals) if abs(v)>1e-8]
    print(r, Q(-sol.fun).limit_denominator(10**6), "balance",Q(-sol.eqlin.marginals[0]).limit_denominator(10**6), "dual", nz)
```

