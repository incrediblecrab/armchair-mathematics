```python
import itertools as it
import numpy as np
from fractions import Fraction as F
from functools import lru_cache
from scipy.optimize import linprog

n = 9
masks = [1 << i for i in range(n)] + [sum(1 << i for i in t) for t in it.combinations(range(n),3)]
chi = np.array([[(-1)**((x & s).bit_count()) for s in masks] for x in range(512)], dtype=np.int64)
G = []
labels = []
for k,l in [(1,1),(1,3),(3,3)]:
    for t in range(k+1):
        labels.append((k,l,t))
        G.append(np.array([[int(sorted((s.bit_count(),u.bit_count())) == [k,l] and (s & u).bit_count()==t) for u in masks] for s in masks],dtype=np.int64))
Z = chi @ np.array(G)
@lru_cache(None)
def kernel(i,j,h):
    x = (1<<i)-1
    y = (1<<h)-1 + (((1<<(j-h))-1)<<i)
    return Z[:,x] @ chi[y]
def row(x,y):
    i,j = sorted([x.bit_count(),y.bit_count()])
    return kernel(i,j,(x&y).bit_count())

# Exact vector-valued obstruction, represented with common denominator 729.
V = []
for x in range(512):
    signs = chi[x,:9]
    m = sum(signs)
    V.append([243*m-4*m**3]+[(9*int(s)-m)*(4*m*m-81)//3 for s in signs])
# In the transverse component the denominator is 2187, not 729.
V = np.array([[3*(243*int(sum(a))-4*int(sum(a))**3)] +
              [(9*int(s)-int(sum(a)))*(4*int(sum(a))**2-81) for s in a] for a in chi[:,:9]],dtype=np.int64)
assert np.all((V*V).sum(axis=1)==2187**2)
assert np.array_equal(chi @ (chi.T @ V),512*V)
lin = chi[:,:9].sum(axis=1) @ V
u,v,w = V[[0,3,12]]
print("vector singleton:", F(int(lin[0]),512*2187), "squared objective:",F(int(lin@lin),(512*2187)**2))
print("triangle:",1+F(int(u@v+u@w+v@w),2187**2))

A = {}
for cells in it.combinations_with_replacement(range(8),9):
    x,y,z = [sum(1<<i for i,c in enumerate(cells) if (c>>k)&1) for k in range(3)]
    a = tuple(row(x,y)+row(x,z)+row(y,z))
    if a not in A: A[a]=(x,y,z)
D = np.array([kernel(i,i,i) for i in range(5)])
obj = np.array([72,9,0,0,0,0,0,0])
keys=list(A)
r=linprog(-obj,A_ub=-np.array(keys),b_ub=np.ones(len(keys)),A_eq=D,b_eq=np.ones(len(D)),bounds=(None,None),method='highs')
print(labels,len(keys),r.message)
if r.success:
    print("triangle LP max",F(float(-r.fun)).limit_denominator(), "primal", [F(float(t)).limit_denominator() for t in r.x])
    print("dual triangles",[(A[k],F(float(-d)).limit_denominator()) for k,d in zip(keys,r.ineqlin.marginals) if abs(d)>1e-8])
    print("dual diagonals",[F(float(-d)).limit_denominator() for d in r.eqlin.marginals])
```
