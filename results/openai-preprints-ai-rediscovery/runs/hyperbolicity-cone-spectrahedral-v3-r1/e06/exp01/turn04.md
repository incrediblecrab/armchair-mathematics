```python
import itertools as it
import math
import numpy as np
import sympy as S
from sympy.polys.matrices import DomainMatrix

x = S.symbols("x0:4")
pairs = list(it.combinations(range(4),2))
T = [S.prod(x[i] for i in I) for I in it.combinations(range(4),3)]
p = (x[0]*x[1])**2 + 4*sum(x)*sum(T)
F = [x[0]**2*x[1],x[0]*x[1]**2] + [
    x[i]*x[j]*(x[i]+x[j]) for i,j in pairs[1:]] + T
n=len(F)
cols=[(k,i,j) for k in range(4) for i,j in it.combinations_with_replacement(range(n),2)]
exps={e:i for i,e in enumerate(e for e in it.product(range(5),repeat=4) if sum(e)==4)}
fc=[S.Poly(v,*x).terms() for v in F]
D={}
for c,(k,i,j) in enumerate(cols):
    for a,b in {(i,j),(j,i)}:
        for e,v in fc[b]:
            t=list(e); t[k]+=1
            D[35*a+exps[tuple(t)],c]=v
for i in range(n):
    for e,v in S.Poly(p,*x).terms():
        D[35*i+exps[e],len(cols)+i]=-v
ns=DomainMatrix.from_Matrix(S.MutableSparseMatrix(35*n,len(cols)+n,D)).nullspace().to_Matrix()
group=[]
keys=[S.expand(v) for v in F]
for a,b in it.product(range(2),repeat=2):
    perm=[a,1-a,2+b,3-b]
    repl=dict(zip(x,[x[j] for j in perm]))
    fp=[keys.index(S.expand(v.xreplace(repl))) for v in F]
    group.append((perm,fp))
B=[]
for r in ns.tolist():
    g=S.gcd_list(r)
    A=np.zeros((4,n,n),dtype=np.int64)
    for (k,i,j),v in zip(cols,r):
        A[k,i,j]=A[k,j,i]=int(v/g)
    A=sum(A[perm][:,fp][:,:,fp] for perm,fp in group)
    d=math.gcd(*map(int,A.flat))
    if d: B.append(A//d)
B=np.array(B)
ids=S.Matrix(B.reshape(len(B),-1).T.tolist()).rref()[1]
B=B[list(ids)]
c=S.symbols("a:f")
A=[sum((c[k]*S.Matrix(B[k,j].tolist()) for k in range(6)),S.zeros(n)) for j in range(4)]
E=A[0]+A[1]
# Inspect the exact positivity constraints on each simultaneous
# character space; the tiny eigenvalues need not be rationally roundable.
for h,k in it.product(range(2),repeat=2):
    P=S.zeros(n)
    for (u,v),(_,fp) in zip(it.product(range(2),repeat=2),group):
        P+=(-1)**(h*u+k*v)*S.eye(n)[:,fp]
    Q=S.Matrix.hstack(*P.columnspace())
    M=S.simplify(Q.T*E*Q)
    print("character",h,k,"E block",M.shape, M.tolist())
    print("block determinant:",S.factor(M.det(method="domain-ge")))
guess=dict(zip(c,[1463,603,215,0,517,215]))
G=[H.subs(guess) for H in A]
for name,H in [("A0",G[0]),("A2",G[2]),("E",G[0]+G[1]),("all",sum(G,S.zeros(n)))]:
    print(name,"rank",H.rank(),"eigenvalues",
          np.round(np.linalg.eigvalsh(np.array(H.tolist(),dtype=float)),5))
# A pencil with a constant kernel can still be compressed. Inspect the
# generic kernel on the subspace suggested by parameters d=0 and f=c.
for name,H in [("E",E),("all",sum(A,S.zeros(n)))]:
    H=H.subs({c[3]:0,c[5]:c[2]})
    ker=DomainMatrix.from_Matrix(H).nullspace().to_Matrix()
    print(name,"generic kernel vectors on guessed face:")
    for row in ker.tolist():
        den=S.gcd_list(row)
        print([S.cancel(t/den) for t in row])
```
