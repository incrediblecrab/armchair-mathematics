```python
import itertools as it
import math
import numpy as np
import sympy as S
from scipy.optimize import linprog
from sympy.polys.matrices import DomainMatrix as DM

# On the full 11-cubic space, search the individual axis kernels of
# the known solution, not just its four-dimensional common kernel.
x = S.symbols("x:4")
F = [x[0]**2*x[1],x[0]*x[1]**2] + [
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
def prim(row):
    d = S.gcd_list(list(row))
    return [int(S.cancel(v/d)) for v in row]
N = DM.from_Matrix(S.SparseMatrix(35*n,len(cols)+n,D)).nullspace().to_Matrix()
B = np.zeros((N.rows,4,n,n),dtype=object)
for a,row in enumerate(N.tolist()):
    for (k,i,j),v in zip(cols,prim(row)):
        B[a,k,i,j] = B[a,k,j,i] = v

U = S.zeros(7,n)
for i in range(6): U[i,i] = 1
U[2,8],U[2,9],U[3,8],U[3,9] = -1,1,1,1
U[4,8],U[4,10],U[5,8],U[5,10] = -1,1,1,1
U[6,7],U[6,8] = 1,1
eye = S.eye(7)
R = [eye[:,[1,4,5,6]],eye[:,[0,2,3,6]],
     S.Matrix.hstack(eye[:,0],eye[:,1],eye[:,3]+eye[:,5],eye[:,6]),
     S.Matrix.hstack(eye[:,0],eye[:,1],eye[:,2]+eye[:,4],eye[:,6]),eye]
Vs = []
for r in R:
    ker = S.Matrix([prim(v) for v in (r.T*U).nullspace()]).lll()
    vs = set()
    for cnt in range(1,ker.rows+1):
        for J in it.combinations(range(ker.rows),cnt):
            for signs in it.product([-1,1],repeat=cnt-1):
                v = ker[J[0],:] + sum((a*ker[i,:] for i,a in zip(J[1:],signs)),S.zeros(1,n))
                vs.add(tuple(prim(v)))
    Vs.append(np.array(sorted(vs,key=lambda v:sum(a*a for a in v)),dtype=object))

for step in range(18):
    m = len(B)
    C = np.concatenate((B,B.sum(axis=1)[:,None]),axis=1)
    constraints, tags, rows, cert = [], [], [], []
    def add(k,v):
        for h in (range(4) if k==4 else [k]):
            constraints.extend((B[:,h] @ v).T.tolist())
    for k,V in enumerate(Vs):
        acts = C[:,k] @ V.T
        forms = np.sum(acts*V.T[None,:,:],axis=1).T
        active = (np.any(B @ V.T,axis=(0,1,2)) if k==4 else np.any(acts,axis=(0,1)))
        for j in np.flatnonzero(active):
            v = V[j]
            if not np.any(forms[j]):
                add(k,v)
                cert.append((k,v.tolist()))
            else:
                tags.append((k,v))
                rows.append(forms[j].tolist())
    print("step",step,"dimension",m,"active nonzero forms",len(rows),
          "active identically zero forms",len(cert),flush=True)
    if not constraints and rows:
        L = np.array(rows,dtype=float)
        scale = np.max(abs(L),axis=0)
        L /= np.where(scale>0,scale,1)
        lp = linprog([1e-3*sum(int(w)**2 for w in v) for _,v in tags],
                     A_eq=np.vstack((L.T,np.ones(len(L)))),
                     b_eq=np.r_[np.zeros(m),1.0],bounds=(0,None),method="highs")
        if lp.success:
            J = list(np.flatnonzero(lp.x>1e-8))
            M = S.Matrix([rows[j]+[1] for j in J]).T
            sol = list(next(iter(S.linsolve((M,S.Matrix([0]*m+[1]))))))
            assert all(not c.free_symbols and c>0 for c in sol)
            assert M*S.Matrix(sol)==S.Matrix([0]*m+[1])
            for j,c in zip(J,sol):
                k,v = tags[j]; add(k,v)
                cert.append((str(c),k,v.tolist()))
        else:
            assert lp.status==2
            print("no nonnegative exact certificate inferred from these directions")
    if not constraints:
        break
    print("first exposing terms",cert[:4])
    Q = DM.from_Matrix(S.Matrix(constraints)).nullspace().to_Matrix()
    assert 0 < Q.rows < m
    T = np.array([prim(r) for r in Q.tolist()],dtype=object)
    B = (T @ B.reshape(m,-1)).reshape(Q.rows,4,n,n)
    # Keep coefficients small by exact lattice basis reduction.
    T = S.Matrix(B.reshape(Q.rows,-1).tolist()).lll()
    B = np.array(T.tolist(),dtype=object).reshape(Q.rows,4,n,n)
print("remaining dimension",len(B))
print("all axes annihilate ker U:",not np.any(B @ np.array(S.Matrix.hstack(*U.nullspace()).tolist(),dtype=object)))
for k in range(4):
    print("axis",k,"remaining joint image dimension",S.Matrix(B[:,k].reshape(-1,n).tolist()).rank())
```
