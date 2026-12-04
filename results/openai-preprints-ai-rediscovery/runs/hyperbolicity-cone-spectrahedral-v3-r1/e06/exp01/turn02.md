```python
import itertools as it
import numpy as np
import sympy as S
from sympy.polys.matrices import DomainMatrix
from scipy.optimize import linprog

# Look for a 7-dimensional cubic space adapted to p = z² + 4 s T.
# Test definiteness at (1,1,0,0), where p=1, not just generic nonsingularity.
x = S.symbols("x0:4")
s, z = sum(x), x[0]*x[1]
T = sum(S.prod(x[i] for i in I) for I in it.combinations(range(4),3))
p = z**2 + 4*s*T
powers = [t for t in it.product(range(5),repeat=4) if sum(t)==4]
ix = {t:i for i,t in enumerate(powers)}
pc = S.Poly(p,*x).terms()
upper = list(it.combinations_with_replacement(range(7),2))
cols = [(k,i,j) for k in range(4) for i,j in upper]

def pencils(F):
    dct = {}
    fc = [S.Poly(f,*x).terms() for f in F]
    for c,(k,i,j) in enumerate(cols):
        for a,b in {(i,j),(j,i)}:
            for t,v in fc[b]:
                u=list(t); u[k]+=1
                dct[35*a+ix[tuple(u)],c]=v
    for i in range(7):
        for t,v in pc: dct[35*i+ix[t],len(cols)+i]=-v
    mat=S.MutableSparseMatrix(245,len(cols)+7,dct)
    ns=DomainMatrix.from_Matrix(mat).nullspace().to_Matrix()
    B=[]
    for row in ns.tolist():
        den=S.gcd_list(row)
        A=np.zeros((4,7,7),dtype=float)
        for coeff,(k,i,j) in zip(row,cols): A[k,i,j]=A[k,j,i]=float(coeff/den)
        B.append(A)
    return np.array(B)

def definite(B):
    n=len(B)
    if n==0: return False
    E=B[:,0]+B[:,1]
    tr=np.trace(E,axis1=1,axis2=2)
    if not np.any(tr): return False
    # Finite separating-hyperplane search; success gives a verifiable
    # witness, failure is not used as an infeasibility certificate.
    rows=list(np.diagonal(E,axis1=1,axis2=2).T)
    for k in range(60):
        A=np.column_stack((-np.array(rows),np.ones(len(rows))))
        r=linprog([0]*n+[-1],A_ub=A,b_ub=np.zeros(len(rows)),
                  A_eq=[[*tr,0]],b_eq=[7],bounds=[(-1000,1000)]*n+[(0,1)],
                  method="highs")
        if not r.success or r.x[-1]<1e-7: return False
        eig,U=np.linalg.eigh(np.einsum("a,aij->ij",r.x[:-1],E))
        if eig[0]>1e-6: return r.x[:-1]
        rows.extend(np.einsum("i,aij,j->a",v,E,v) for v in U.T[eig<1e-7])
    return False

count=0
for b,c in it.product([0,1],repeat=2):
    # The four cross-pair cubics vanish at the required difference points.
    cross=[x[i]*x[j]*(x[i]+x[j]+b*x[1-i]+c*x[5-j])
           for i in [0,1] for j in [2,3]]
    for tag,q in [("T",T)]+[
        ((u,v),x[2]*x[3]*(x[2]+x[3]+u*(x[0]+x[1]))+v*z*(x[2]+x[3]))
        for u,v in it.product([-1,0,1],repeat=2)]:
        F=[z*x[0],z*x[1],q]+cross
        B=pencils(F)
        w=definite(B)
        if w is not False:
            count+=1
            L=np.einsum("a,akij->kij",w,B)
            print("definite candidate",b,c,tag,"dim",len(B),
                  "axis inertias (+,-)",[(sum(v>1e-6),sum(v< -1e-6))
                                         for v in np.linalg.eigvalsh(L)])
        elif tag=="T":
            print("T space",b,c,"kernel dimension",len(B),"no definite witness")
print("number of definite spaces found:",count)
```
