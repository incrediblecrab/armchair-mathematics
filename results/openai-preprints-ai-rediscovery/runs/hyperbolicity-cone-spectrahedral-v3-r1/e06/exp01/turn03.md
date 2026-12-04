```python
import itertools as it
import math
import numpy as np
import sympy as S
from sympy.polys.matrices import DomainMatrix
from scipy.optimize import linprog

# Work on the entire cubic space. Averaging over the two pair swaps
# preserves definiteness at (1,1,0,0); no seven-dimensional ansatz is needed.
x = S.symbols("x0:4")
pairs = list(it.combinations(range(4), 2))
T = [S.prod(x[i] for i in I) for I in it.combinations(range(4),3)]
p = (x[0]*x[1])**2 + 4*sum(x)*sum(T)
F = [x[0]**2*x[1],x[0]*x[1]**2] + [
    x[i]*x[j]*(x[i]+x[j]) for i,j in pairs[1:]] + T
n = len(F)
cols = [(k,i,j) for k in range(4)
        for i,j in it.combinations_with_replacement(range(n),2)]
exps = {e:i for i,e in enumerate(e for e in it.product(range(5),repeat=4) if sum(e)==4)}
fc = [S.Poly(v,*x).terms() for v in F]
D = {}
for c,(k,i,j) in enumerate(cols):
    for a,b in {(i,j),(j,i)}:
        for e,v in fc[b]:
            t = list(e); t[k] += 1
            D[35*a+exps[tuple(t)],c] = v
for i in range(n):
    for e,v in S.Poly(p,*x).terms():
        D[35*i+exps[e],len(cols)+i] = -v
ns = DomainMatrix.from_Matrix(S.MutableSparseMatrix(35*n,len(cols)+n,D)).nullspace().to_Matrix()
group = []
keys = [S.Poly(v,*x).as_expr() for v in F]
for a,b in it.product(range(2),repeat=2):
    perm = [a,1-a,2+b,3-b]
    repl = dict(zip(x,[x[j] for j in perm]))
    fp = [keys.index(S.Poly(v.xreplace(repl),*x).as_expr()) for v in F]
    group.append((perm,fp))
B = []
for r in ns.tolist():
    g = S.gcd_list(r)
    A = np.zeros((4,n,n),dtype=np.int64)
    for (k,i,j),v in zip(cols,r):
        A[k,i,j] = A[k,j,i] = int(v/g)
    A = sum(A[perm][:,fp][:,:,fp] for perm,fp in group)
    d = math.gcd(*map(int,A.flat))
    if d: B.append(A//d)
B = np.array(B)
ids = S.Matrix(B.reshape(len(B),-1).T.tolist()).rref()[1]
B = B[list(ids)]
E = B[:,0]+B[:,1]
print("symmetric parameter dimension:",len(B))
print("common E kernel:",S.Matrix(E.reshape(-1,n).tolist()).nullspace())

# Upper-bound lambda_min by sampled Rayleigh quotients; a returned
# interior point is accepted only after an exact check, independently of LP.
rows = list(np.diagonal(E,axis1=1,axis2=2).T)
tr = np.trace(E,axis1=1,axis2=2)
for step in range(140):
    lp = linprog([0]*len(B)+[-1],
                 A_ub=np.column_stack((-np.array(rows),np.ones(len(rows)))),
                 b_ub=np.zeros(len(rows)), A_eq=[[*tr,0]], b_eq=[n],
                 bounds=[(-100,100)]*len(B)+[(None,1)], method="highs")
    if not lp.success:
        print("LP stopped:",lp.message)
        break
    c = lp.x[:-1]
    ev,U = np.linalg.eigh(np.einsum("a,aij->ij",c,E))
    if ev[0]>1e-6 or step==139 or (lp.x[-1]<1e-8 and ev[0]>-1e-8):
        print("step, LP upper bound, E eigenvalues:",step,lp.x[-1],np.round(ev,7))
        print("parameters:",np.round(c,8))
        for den in [8,32,128,512,2048,8192]:
            z = np.rint(c*den).astype(np.int64)
            if not np.any(z): continue
            z //= math.gcd(*map(int,z))
            A = [S.Matrix(v.tolist()) for v in np.einsum("a,akij->kij",z,B)]
            H = A[0]+A[1]
            if not all(H[:i,:i].det(method="domain-ge")>0 for i in range(1,n+1)):
                continue
            print("exact positive definite E; integer parameters",z.tolist())
            print("exact axis ranks:",[v.rank() for v in A])
            # Factor the multiplier on each representative split line,
            # retaining simple integers and testing p-divisibility exactly.
            s=S.symbols("s")
            for k in (0,2):
                y=[2,3,5,7]; y[k]=s
                L=sum((v*M for v,M in zip(y,A)),S.zeros(n))
                q,rem=S.div(L.det(method="domain-ge"),p.subs(dict(zip(x,y))),s)
                print("axis",k,"remainder",rem,"multiplier factors (degree,multiplicity)",
                      [(S.degree(v,s),m) for v,m in S.factor_list(q)[1]])
            break
        break
    rows.extend(np.einsum("i,aij,j->a",u,E,u)
                for u in U.T[ev < lp.x[-1]-1e-8])
```
