```python
import itertools as it
import math
import numpy as np
import sympy as S
from scipy.optimize import linprog
from sympy.polys.matrices import DomainMatrix as DM

# Are there other PSD starting pencils in the full 11-cubic template?
# Use the known 7-pencil only to propose exposing vectors. Accept a
# facial reduction only after verifying its nonnegative dual certificate
# exactly against ALL remaining parameters, without swap symmetry.
x = S.symbols("x:4")
F = [x[0]**2*x[1], x[0]*x[1]**2] + [
    x[i]*x[j]*(x[i]+x[j]) for i,j in list(it.combinations(range(4),2))[1:]
] + [S.prod(t) for t in it.combinations(x,3)]
p = (x[0]*x[1])**2 + 4*sum(x)*sum(F[-4:])
n = len(F)
cols = [(k,i,j) for k in range(4) for i,j in it.combinations_with_replacement(range(n),2)]
ex = {t:i for i,t in enumerate(t for t in it.product(range(5),repeat=4) if sum(t)==4)}
fc = [S.Poly(v,*x).terms() for v in F]
D = {}
for c,(k,i,j) in enumerate(cols):
    for a,b in {(i,j),(j,i)}:
        for t,v in fc[b]:
            q = list(t); q[k] += 1
            D[35*a+ex[tuple(q)],c] = v
for i in range(n):
    for t,v in S.Poly(p,*x).terms():
        D[35*i+ex[t],len(cols)+i] = -v
N = DM.from_Matrix(S.SparseMatrix(35*n,len(cols)+n,D)).nullspace().to_Matrix()
def primitive(row):
    d = S.gcd_list(list(row))
    return [int(S.cancel(v/d)) for v in row]
B = np.zeros((N.rows,4,n,n),dtype=object)
for a,row in enumerate(N.tolist()):
    for (k,i,j),v in zip(cols,primitive(row)):
        B[a,k,i,j] = B[a,k,j,i] = v

# G=UF is the known 7-cubic template. Any full-space solution of the
# form U^T L U annihilates ker U at all axes. Test if PSD forces this.
U = S.zeros(7,n)
for i in range(6): U[i,i] = 1
U[2,8],U[2,9] = -1,1
U[3,8],U[3,9] = 1,1
U[4,8],U[4,10] = -1,1
U[5,8],U[5,10] = 1,1
U[6,7],U[6,8] = 1,1
K = np.array(S.Matrix.hstack(*U.nullspace()).tolist(),dtype=int)
vs = []
for t in it.product(range(-2,3),repeat=4):
    if math.gcd(*t)==1 and next(a for a in t if a)!=-abs(next(a for a in t if a)):
        vs.append(K @ np.array(t))
proofs = []
for step in range(20):
    m = len(B)
    print("step",step,"parameter dimension",m,flush=True)
    # Index 4 denotes the sum of the four PSD matrices. If it kills
    # a vector, every axis kills that vector.
    C = np.concatenate((B,B.sum(axis=1)[:,None]),axis=1)
    rows, tags = [], []
    for v in vs:
        act = C @ v
        for k in [4,0,1,2,3]:
            if not np.any(act[:,:4] if k==4 else act[:,k]):
                continue
            rows.append(list(act[:,k] @ v))
            tags.append((k,v))
    if not rows:
        print("all axes annihilate ker U identically")
        break
    d = np.array(rows,dtype=float).T
    lp = linprog(np.zeros(len(rows)),
                 A_eq=np.vstack((d,np.ones(len(rows)))),
                 b_eq=np.r_[np.zeros(m),1.0],bounds=(0,None),method="highs")
    if not lp.success:
        print("no certificate on sampled vectors; not evidence of a feasible larger pencil")
        break
    J = list(np.flatnonzero(lp.x>1e-8))
    M = S.Matrix([rows[j]+[1] for j in J]).T
    sol = S.linsolve((M,S.Matrix([0]*m+[1])))
    coeff = list(next(iter(sol)))
    assert not any(c.free_symbols for c in coeff) and all(c>0 for c in coeff)
    assert M*S.Matrix(coeff)==S.Matrix([0]*m+[1])
    constraints = []
    certificate = []
    for j,c in zip(J,coeff):
        k,v = tags[j]
        certificate.append((str(c),k,v.tolist()))
        for h in (range(4) if k==4 else [k]):
            constraints.extend((B[:,h] @ v).T.tolist())
    ker = DM.from_Matrix(S.Matrix(constraints)).nullspace().to_Matrix()
    assert 0<ker.rows<m
    T = np.array([primitive(r) for r in ker.tolist()],dtype=object)
    B = (T @ B.reshape(m,-1)).reshape(ker.rows,4,n,n)
    proofs.append(certificate)
print("exact exposing certificates (positive weight, axis or sum=4, vector):")
for row in proofs: print(row)
print("remaining dimension:",len(B),"all axis ranges in template:",
      not np.any(B @ K))
```
