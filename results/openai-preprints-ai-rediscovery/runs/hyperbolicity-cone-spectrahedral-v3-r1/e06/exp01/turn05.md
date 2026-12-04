```python
import itertools as I, math
import sympy as S, numpy as np
from sympy.polys.matrices import DomainMatrix as DM

x=S.symbols("x:4")
F=[x[0]**2*x[1],x[0]*x[1]**2]+[x[i]*x[j]*(x[i]+x[j]) for i,j in list(I.combinations(range(4),2))[1:]]+[x[i]*x[j]*x[k] for i,j,k in I.combinations(range(4),3)]
p=(x[0]*x[1])**2+4*sum(x)*sum(F[-4:])
n=len(F); cols=list(I.product(range(4),I.combinations_with_replacement(range(n),2)))
ix={t:i for i,t in enumerate(t for t in I.product(range(5),repeat=4) if sum(t)==4)}
fc=[S.Poly(v,*x).terms() for v in F]; D={}
for c,(k,(i,j)) in enumerate(cols):
    for a,b in {(i,j),(j,i)}:
        for t,v in fc[b]:
            u=list(t); u[k]+=1; D[35*a+ix[tuple(u)],c]=v
for i in range(n):
    for t,v in S.Poly(p,*x).terms(): D[35*i+ix[t],len(cols)+i]=-v
N=DM.from_Matrix(S.MutableSparseMatrix(35*n,len(cols)+n,D)).nullspace().to_Matrix()
G=[]; keys=list(map(S.expand,F))
for a,b in I.product(range(2),repeat=2):
    perm=[a,1-a,2+b,3-b]; repl=dict(zip(x,[x[j] for j in perm]))
    G.append((perm,[keys.index(S.expand(v.xreplace(repl))) for v in F]))
B=[]
for r in N.tolist():
    d=S.gcd_list(r); A=np.zeros((4,n,n),dtype=np.int64)
    for (k,(i,j)),v in zip(cols,r): A[k,i,j]=A[k,j,i]=int(v/d)
    A=sum(A[pm][:,fp][:,:,fp] for pm,fp in G); d=math.gcd(*map(int,A.flat))
    if d: B.append(A//d)
B=np.array(B); B=B[list(S.Matrix(B.reshape(len(B),-1).T.tolist()).rref()[1])]
# LP near the rational face a=b+4c, e=b/2+c, f=c, d=0.
u=S.symbols('u')
W=[sum((v*S.Matrix(H.tolist()) for v,H in zip([2*u+8,2*u,2,0,u+2,2],B[:,k])),S.zeros(n)) for k in range(4)]
E=W[0]+W[1]
for v in [0,1,2,3,4,5,8]:
    M=[H.subs(u,v) for H in W]; H=M[0]+M[1]
    inds=H.rref()[1]; H=H.extract(inds,inds)
    print("u",v,"rank E, all, axes",len(inds),sum(M,S.zeros(n)).rank(),[T.rank() for T in M],
          "E principal minors signs",[S.sign(H[:i,:i].det(method="domain-ge")) for i in range(1,len(inds)+1)])
inds=E.subs(u,3).rref()[1]; print("compressed indices",inds)
H=E.extract(inds,inds)
print("compressed E determinant",S.factor(H.det(method="domain-ge")))
print("axis PSD diagonal pivots:")
for k in (0,2):
    J=W[k].subs(u,3).rref()[1]; H=W[k].extract(J,J)
    print(k,[S.factor(H[:i,:i].det(method="domain-ge")) for i in range(1,len(J)+1)])
# Export the face in sparse exact coordinates for continuation, if positive.
print("compressed pencil entries (k,i,j,constant,slope)")
for k,H in enumerate(W):
    M=H.extract(inds,inds)
    print(k,[(i,j,int(M[i,j].subs(u,0)),int(M[i,j].diff(u))) for i,j in I.combinations_with_replacement(range(len(inds)),2) if M[i,j]!=0])
```
