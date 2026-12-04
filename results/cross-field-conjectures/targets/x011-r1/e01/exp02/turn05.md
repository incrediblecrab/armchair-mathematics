```python
from itertools import product
from math import comb
import sympy as s

# Check whether the all-seed Helstrom certificates actually need the seed
# restriction. For any normalized input,B1,B2 Choi state Omega=J/2,
# two correlations on perpendicular input axes are anticommuting Pauli
# strings, even when the independently chosen output axes are not aligned.
I = s.eye(2)
P = [s.Matrix([[0,1],[1,0]]), s.Matrix([[0,-s.I],[s.I,0]]), s.diag(1,-1)]
K = s.kronecker_product
u = s.symbols('u:3', real=True)
v = s.symbols('v:3', real=True)
U = sum((x*p for x,p in zip(u,P)), s.zeros(2))
V = sum((x*p for x,p in zip(v,P)), s.zeros(2))
A = K(P[1].T,U,I)
B = K(P[2].T,I,V)
assert (A*B+B*A).expand() == s.zeros(8)
h,k = s.symbols('h k',real=True)
assert ((h*A+k*B)**2-(h*h*sum(x*x for x in u)+k*k*sum(x*x for x in v))*s.eye(8)).expand()==s.zeros(8)
print("For unit output axes (h*A+k*B)^2=(h^2+k^2)I. Thus <A>^2+<B>^2<=1 in every Choi state.")
print("Choosing the two output axes along T1*e and T2*f proves ||T1*e||^2+||T2*f||^2<=1 for e perpendicular f.")
print("Swap e,f and average: KyFan2(Q)<=1 for Q=(T1^t*T1+T2^t*T2)/2, for EVERY qubit broadcaster.")
print("Translations do not enter the Helstrom norms since each input sign is unbiased.")

# A certificate for individual-bit Fourier rows d_j (or four equal-sized
# blocks expanded to individual rows). If the d_j form one orbit up to
# signs under a finite orthogonal group, there is no need to grid the
# encodings, seed, or relative rotation. Let G=sum_j d_j*d_j^t.
# Squared norm sum <= n tr(QG) <= n max(lambda_max(G),tr(G)/2).
# The latter inequality follows by bounding Q by diag(q,1-q,1-q)
# in its top eigenbasis for q>=1/2; if q<=1/2 use Q<=I/2.
# Bessel: tr(G)<=1. If lambda_max(G) is multiple, it is <=tr(G)/2.
# If simple with unit eigenvector z, the group preserves its line,
# so all |z.d_j| are equal. Hence sqrt(n*lambda_max(G))=sum|z.d_j|
# <= E|sum_j sign(z.d_j)*eps_j| = beta_n, directly from d_j=E[eps_j*r].
# This certifies the four independent Helstrom readouts even if neither
# Bob's optimal readouts are related by the symmetry.
beta=lambda n:s.Rational(n*comb(n-1,(n-1)//2),2**(n-1))
n=s.symbols('n',positive=True, integer=True)
print("beta_n >= sqrt(n/2): beta_2=1; for even n, beta_(n+2)/beta_n=(n+1)/n,")
print("and (n+1)^2-n(n+2) =",s.expand((n+1)**2-n*(n+2)),"; beta_(n+1)/beta_n=(n+1)/n.")
for j in range(2,122,2):
    assert beta(j+1)/beta(j)==beta(j+2)/beta(j)==s.Rational(j+1,j)
print("Thus any signed-transitive set of Fourier rows is certified for every n and every Choi matrix.")

# Direct Eq. (61) calculation with four distinct nonorthogonal axes,
# neither receiver's optimizers prescribed. Use the whole disphenoid
# family (independent positive coordinate lengths); no angular grid.
F=s.Matrix([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])
x,y,z=s.symbols('x y z',positive=True)
t=s.sqrt(x*x+y*y+z*z)
axes=F*s.diag(x,y,z)
D=s.zeros(4,3)
for bits in product((-1,1),repeat=4):
    b=s.Matrix(bits)
    w=axes.T*b
    if w!=s.zeros(3,1):
        D+=b*w.T/(16*s.sqrt(w.dot(w)))
D=s.simplify(D)
C=s.diag(*[(1+2*a/t)/8 for a in (x,y,z)])
assert s.simplify(D-F*C)==s.zeros(4,3)
assert s.simplify(D.T*D-4*C*C)==s.zeros(3)
print("All x,y,z>0: normalized sign-sum encoding has D=F diag((1+2*a/t)/8);")
print("norm-sum bound = 4 max(max C_jj, sqrt(tr(C^2)/2)).")
print("Rank-one term <= 3/2. The trace term squared <= (7+4*sqrt(3))/8 < 9/4.")
assert 11**2>16*3

# One member certified from the Gram-form Choi and the optimal projectors.
D=D.subs({x:1,y:2,z:2})
w=s.Matrix([4,0,0,1,0,1,2,0])
J=(w*w.T+w[::-1,:]*w[::-1,:].T)/22
assert s.Matrix(2,2,lambda i,j:sum(J[4*i+k,4*j+k] for k in range(4)))==I
def T(i):
    return s.Matrix(3,3,lambda j,k:s.trace(J*K(P[k].T,P[j] if i==0 else I,P[j] if i else I))/2)
print("Explicit n=4 D:",D)
for i in range(2):
    M=T(i)
    axes_i=[]
    for g in range(4):
        vout=M*D.row(g).T
        axis=vout/s.sqrt(vout.dot(vout))
        O=sum((p*a for p,a in zip(P,axis)),s.zeros(2))
        E=(I+O)/2
        assert s.simplify(E.H-E)==s.zeros(2) and s.simplify(E*E-E)==s.zeros(2)
        axes_i.append(axis)
    score=s.Rational(1,2)
    for bits in product((-1,1),repeat=4):
        v0=(F*s.diag(1,2,2)).T*s.Matrix(bits)
        r=v0/s.sqrt(v0.dot(v0)) if v0.dot(v0) else v0
        score+=sum(bits[g]*axes_i[g].dot(M*r) for g in range(4))/128
    score=s.simplify(score)
    assert (s.Rational(11,16)-score).is_positive
    print("receiver",i+1,"T=",M.diagonal(),"Eq.(61)=",score,"< 11/16")
```
