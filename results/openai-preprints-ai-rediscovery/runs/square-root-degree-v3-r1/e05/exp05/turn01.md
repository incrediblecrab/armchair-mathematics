```python
from itertools import product, combinations
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import linprog

T = 0xe0ecea7f01a8c8f8
n = 6
f = [1 - 2*((T >> x) & 1) for x in range(1 << n)]
w = [sum(y * (-1)**((s & x).bit_count()) for x, y in enumerate(f))
     for s in range(1 << n)]
support = [s for s, z in enumerate(w) if z]
maximal = [s for s in support if not any(t != s and t & s == s for t in support)]
pairs = list(combinations(range(n), 2))
target = sp.Matrix([1] + [sp.Rational(w[1 << i], 64) for i in range(n)] + [0]*len(pairs))
print("spectrum (mask,64*coefficient)", [(s,w[s]) for s in support])
print("maximal", maximal, "target means", list(target[1:7]))
atoms = []
for s in maximal:
    ix = [i for i in range(n) if s >> i & 1]
    for signs in product((-1,1), repeat=len(ix)):
        v = [0]*n
        for i,k in zip(ix,signs):
            v[i] = k
        atoms.append((s,tuple(v)))
def col(v):
    return [1,*v,*[v[i]*v[j] for i,j in pairs]]
A = sp.Matrix([col(v) for s,v in atoms]).T
Af, bf = np.array(A,dtype=float), np.array(target,dtype=float).ravel()
res = linprog(np.zeros(len(atoms)), A_eq=Af, b_eq=bf, bounds=(0,None), method='highs-ds')
print(A.shape,res.message)
if res.success:
    I = np.flatnonzero(res.x > 1e-8).tolist()
    B = A[:,I]
    p, params = B.gauss_jordan_solve(target)
    assert not params.rows and B*p == target and all(z > 0 for z in p)
    print("verified rational law", [(atoms[k],str(z)) for k,z in zip(I,p)])
else:
    # Normalize a Farkas separator to b·y = -1; reconstruct and check exactly.
    sep = linprog(np.zeros(A.rows),A_ub=-Af.T,b_ub=np.zeros(A.cols),
                  A_eq=bf[None,:],b_eq=[-1],bounds=(None,None),method='highs-ds')
    assert sep.success,sep.message
    for limit in [100,10000,1000000]:
        y = sp.Matrix([sp.Rational(Fraction(float(z)).limit_denominator(limit)) for z in sep.x])
        if min(A.T*y) >= 0 and target.dot(y) < 0:
            print("verified separator",list(y),"target pairing",target.dot(y))
            break
    else:
        print("separator needs active-set reconstruction",sep.x.tolist())
```
