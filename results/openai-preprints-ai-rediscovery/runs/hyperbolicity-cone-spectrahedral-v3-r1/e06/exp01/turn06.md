```python
import itertools as it
import random
import sympy as S
from sympy.polys.matrices import DomainMatrix as DM

data = [
 [(1,1,0,2),(1,4,2,0),(1,5,2,0),(1,6,2,1),(4,4,8,0),(4,5,8,-4),(4,6,8,0),(5,5,8,0),(5,6,8,-4),(6,6,10,0)],
 [(0,0,0,2),(0,2,2,0),(0,3,2,0),(0,6,2,1),(2,2,8,0),(2,3,8,-4),(2,6,8,0),(3,3,8,0),(3,6,8,-4),(6,6,10,0)],
 [(0,0,-2,8),(0,1,-2,7),(0,3,0,4),(0,5,0,4),(0,6,-2,8),(1,1,-2,8),(1,3,0,4),(1,5,0,4),(1,6,-2,8),(3,3,8,0),(3,5,8,0),(3,6,0,4),(5,5,8,0),(5,6,0,4),(6,6,0,8)],
 [(0,0,-2,8),(0,1,-2,7),(0,2,0,4),(0,4,0,4),(0,6,-2,16),(1,1,-2,8),(1,2,0,4),(1,4,0,4),(1,6,-2,16),(2,2,8,0),(2,4,8,0),(2,6,16,4),(4,4,8,0),(4,6,16,4),(6,6,32,24)]
]
def pencil(u):
    A=[S.zeros(7) for _ in data]
    for H,entries in zip(A,data):
        for i,j,b,m in entries: H[i,j]=H[j,i]=b+m*u
    return A

x=S.symbols('x:4')
p=(x[0]*x[1])**2+4*sum(x)*sum(S.prod(t) for t in it.combinations(x,3))
for u in [1,2]:
    A=pencil(u)
    L=sum((v*H for v,H in zip(x,A)),S.zeros(7))
    q,r=S.div(L.det(method="domain-ge"),p,*x)
    print("u",u,"remainder",r,"multiplier",S.factor(q),flush=True)

# Necessity of range support: along y+t e_k with L(y)>0, whiten L(y)
# and diagonalize A_k. The normalized target is a/p(y+t e_k)=O(t^-2).
# The normalized compound quadratic form is a SUM of nonnegative terms
# w_ij²/((1+t lambda_i)(1+t lambda_j)); hence w has no kernel index.
eye=S.eye(7)
R={0:eye[:,[1,4,5,6]], 2:eye[:,[0,1,3,6]]}
R[2][:,2]=eye[:,3]+eye[:,5]
pairs=list(it.combinations(range(4),2)); sym=list(it.combinations_with_replacement(range(6),2))
rng=random.Random(9381)
ys=[tuple(rng.randint(1,7) for _ in x) for t in range(40)]
for u in [1,2,S.Rational(3,2)]:
    A=pencil(u)
    for k in (0,2):
        a=p.diff(x[k],2)/2
        eq=[]
        for y in ys:
            L=sum((v*H for v,H in zip(y,A)),S.zeros(7))
            G=R[k].T*L.inv()*R[k]
            C=S.Matrix(6,6,lambda i,j: G[pairs[i][0],pairs[j][0]]*G[pairs[i][1],pairs[j][1]]
                                     -G[pairs[i][0],pairs[j][1]]*G[pairs[i][1],pairs[j][0]])
            yy=dict(zip(x,y))
            row=[(1 if i==j else 2)*C[i,j] for i,j in sym]+[a.subs(yy)/p.subs(yy)]
            den=S.ilcm(*(v.q for v in row))
            eq.append([int(den*v) for v in row])
        # Linearized Pluecker equation on Z=w w^T, in lexicographic wedge order.
        eq.append([int(ij==(0,5))-int(ij==(1,4))+int(ij==(2,3)) for ij in sym]+[0])
        M=DM.from_Matrix(S.Matrix(eq))
        red,piv=M.rref()
        print("u,k",u,k,"rank",len(piv),"inconsistent",21 in piv,flush=True)
        if 21 not in piv:
            t=S.symbols('z:21')
            U=red.to_Matrix()
            sol={t[j]:U[i,21]-sum(U[i,h]*t[h] for h in range(21) if h not in piv)
                 for i,j in enumerate(piv)}
            Z=S.zeros(6)
            for ij,v in zip(sym,t):
                i,j=ij; Z[i,j]=Z[j,i]=sol.get(v,v)
            print("diagonal",list(Z.diagonal()),"free indices",[i for i in range(21) if i not in piv])
            print("Gram",Z.tolist(),flush=True)
```
