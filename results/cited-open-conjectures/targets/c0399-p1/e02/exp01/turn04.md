```python
from fractions import Fraction
from math import gcd, lcm, prod
import numpy as np
import sympy as S

def adj(n, edges):
    M = np.zeros((n,n), dtype=object)
    for i,j,a,b in edges:
        M[i,j], M[j,i] = a,b
    return M

def simple(n, edges):
    return adj(n, [(i,j,1,1) for i,j in edges])

def grid(M,N):
    return np.kron(M,np.eye(len(N),dtype=object)), np.kron(np.eye(len(M),dtype=object),N)

def double_check(name,G,F,h,h1):
    n=len(G)
    A=G+F
    side,rat,todo={0:0},{0:Fraction(1)},[0]
    for i in todo:
        for j in range(n):
            if A[i,j]:
                dj=rat[i]*Fraction(A[i,j],A[j,i])
                if j not in side:
                    side[j],rat[j]=1-side[i],dj
                    todo.append(j)
                assert rat[j]==dj and side[j]!=side[i]
    ds=[int(rat[j]*lcm(*(a.denominator for a in rat.values()))) for j in range(n)]
    ds=[a//gcd(*ds) for a in ds]
    L=lcm(*ds)
    w=np.array([L//a for a in ds]*2,dtype=object)
    B=(G-F)*np.array([1-2*side[j] for j in range(n)],dtype=object)
    I=np.eye(n,dtype=object)
    M0=np.block([[B,-I],[I,np.zeros_like(B)]])
    M=M0.copy()
    X0=[Fraction(1)]*n+[Fraction(S.prime(i+1)) for i in range(n)]
    X=X0.copy()
    mutations=0
    peak=0
    for t in range(2*(h+h1)):
        for k in range(n):
            if side[k]!=t%2:
                continue
            col,row=M[:,k].copy(),M[k].copy()
            # R is the log-X linear map for factoring out the negative monomial:
            # p'=R p+e_k ell(u), u=col.p, ell(u)=log(1+exp(u)).
            R=np.eye(2*n,dtype=object)
            R[k]=np.maximum(-col,0)
            R[k,k]=-1
            N=M+np.outer(np.maximum(col,0),np.maximum(row,0))-np.outer(np.maximum(-col,0),np.maximum(-row,0))
            N[k,:],N[:,k]=-row,-col
            K,Knext=M*w,N*w
            assert np.array_equal(K,-K.T)
            # Exact coefficients of p^T K dp in the pulled-back one-form.
            # Difference = w_k*(ell(u) du-u d ell(u)) = 2*w_k*d RogersL.
            assert np.array_equal(R.T@Knext@R,K)
            assert np.array_equal(Knext[k]@R,w[k]*col)
            assert not N[n:,n:].any()   # sign coherence prevents a frozen/frozen arrow
            plus=prod(X[i]**col[i] for i in range(2*n) if col[i]>0)
            minus=prod(X[i]**(-col[i]) for i in range(2*n) if col[i]<0)
            X[k]=(plus+minus)/X[k]
            peak=max(peak,X[k].numerator.bit_length(),X[k].denominator.bit_length())
            M=N
            mutations+=1
    assert np.array_equal(M,M0) and X==X0
    print(name, "mutations",mutations,"d",ds,"integral Rogers weights",list(w[:n]),
          "local form identities and full extended matrix return: exact;",
          "rational seed returned, peak bits",peak)

G=adj(5,[(0,1,1,1),(1,2,2,1),(3,4,3,1)])
F=adj(5,[(0,4,1,1),(1,3,1,3),(2,4,1,2)])
double_check("rank-5 mixed",G,F,6,6)
r=S.sqrt(3)
v=S.Matrix([1,r,2,1,r])
assert S.Matrix(G.tolist()).T*v==r*v and S.Matrix(F.tolist()).T*v==r*v
Bt=S.diag(1,-1,1,1,-1)*S.Matrix((G-F).tolist()).T
obstruction=S.Matrix([[1,0,0,1,0]])
assert obstruction*Bt==S.zeros(1,5) and (obstruction*v)[0]==2
print("rank-5 independent PF reference v =",tuple(v),
      "; (e0+e3)^T B^T=0 but (e0+e3)^T v=2")

M=adj(2,[(0,1,2,1)])
N=adj(2,[(0,1,3,1)])
double_check("B2 x G2",*grid(M,N),4,6)
A2=simple(2,[(0,1)])
A4=simple(4,[(0,1),(1,2),(2,3)])
double_check("A2 x A4",*grid(A2,A4),3,5)
double_check("rank-9 mixed",
             simple(9,[(0,1),(1,2),(2,3),(3,4),(5,6),(5,7),(5,8)]),
             simple(9,[(0,6),(6,4),(1,5),(5,3),(7,2),(2,8)]),6,4)
```
