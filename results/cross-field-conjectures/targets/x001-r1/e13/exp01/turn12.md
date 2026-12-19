```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from itertools import product
from fractions import Fraction as F
from math import gcd
import numpy as np

# Replace the finite Alice dictionaries by continuous sets of six independent
# unit vectors. Only the two within-triple Grams are constrained. The nine
# between-triple inner products, both ambient dimensions, and Bob are free.
edges = [(0,0,1),(1,0,-1),(1,1,1),(0,1,-1)]
def oriented(t):
    N=np.zeros((6,6),dtype=int)
    for h,(a,b,o) in enumerate(edges):
        T=np.array(t[h]).reshape(3,3)
        N[3*a:3*a+3,3*b:3*b+3]=(-1)**(a*b)*(T if o==1 else T.T)
    return N,2*sum(t[0])
def cyclic(q):
    return oriented([[q[3*h+(j-i)%3] for i,j in product(range(3),repeat=2)]
                     for h in range(4)])
cases=[
    ("seed",cyclic((5,1,1,5,1,1,1,5,1,5,1,1))),
    ("den6",cyclic((0,0,2,0,1,1,0,1,1,0,1,1))),
    ("den9",cyclic((0,1,2)*4)),
    ("den5",oriented([[0,0,1,1,0,1,0,2,0],[0,0,1,1,0,1,1,1,0],
                      [0,1,1,1,0,0,1,1,0],[0,1,1,1,0,1,0,1,0]]))]
signs=np.array([(1,)+s for s in product((-1,1),repeat=5)])
patterns=list(product((-1,1),repeat=3))
def gram(p,t):
    a,b,c=p
    return t.denominator*np.eye(3,dtype=int)+t.numerator*np.array(
        [[0,a,b],[a,0,c],[b,c,0]],dtype=int)

# For H=H0+H1, ||H||_F^2 <= 2(||H0||_F^2+||H1||_F^2)
# = <K,G_B>.  K=2 sum_a M_a^T G_a M_a is affine in the *two*
# within-triple Grams. A diagonal majorant bounds every Bob Gram, and
# majorants can be interpolated across the whole product of the two hulls.
def pd(A):
    A=[[int(v) for v in row] for row in A]
    old=1
    while A:
        p=A[0][0]
        if p<=0: return False
        A=[[(p*A[i][j]-A[i][0]*A[0][j])//old
            for j in range(1,len(A))] for i in range(1,len(A))]
        old=p
    return True

# Obtain a rational diagonal using a log-det barrier. Only integer Sylvester
# pivots are used to accept the certificate. The signs yield lower bounds
# on THIS relaxation; exceeding 1 there is not a counterexample.
def diag_cert(K,D):
    Z=K/D
    Q=10**7
    p=np.sum(abs(Z),axis=1)+.5
    for mu in (.1,.02,.004,.0008,.00016,.000032,.0000064,.00000128,
               .000000256,.0000000512):
        for it in range(28):
            A=np.diag(p)-Z
            W=np.linalg.inv(A)
            g=1-mu*np.diag(W)
            if max(abs(g))<2e-7: break
            step=np.linalg.solve(mu*(W*W),-g)
            slope=g@step
            if slope>=0 or -slope<1e-19: break
            alpha=1.
            logdet=np.linalg.slogdet(A)[1]
            for _ in range(50):
                T=A+np.diag(alpha*step)
                if np.linalg.eigvalsh(T)[0]>0 and (
                    alpha*sum(step)-mu*(np.linalg.slogdet(T)[1]-logdet)
                    <= .01*alpha*slope):
                    break
                alpha*=.5
            else: break
            p+=alpha*step
    v=np.ceil(Q*p).astype(int)+1
    assert pd(D*np.diag(v)-Q*K)
    return F(int(v.sum()),Q),v

for name,(N,d) in cases:
    assert abs(signs@N).sum(1).max()==d
    for t in (F(1,5),F(1,4),F(3,10),F(1,2)):
        neg=[p for p in patterns if np.prod(p)==-1]
        answers={}
        for p,q in product(patterns,repeat=2):
            A,B=gram(p,t),gram(q,t)
            K=2*(N[:3].T@A@N[:3]+N[3:].T@B@N[3:])
            D=d*d*t.denominator
            up,diag=diag_cert(K,D)
            vals=(signs*(signs@K)).sum(1)
            lo=F(int(max(vals)),D)
            assert lo<=up
            answers[p,q]=(up,lo,diag)
        for title,keys in [("cube",list(answers)),("negative-product tetrahedron",
                                                    list(product(neg,repeat=2)))]:
            worst=max(keys,key=lambda k:answers[k][0])
            up,_,diag=answers[worst]
            print(name,"|offdiag| scale",t,title,
                  "all-angle squared upper",up,"certified corners",
                  sum(answers[k][0]<=1 for k in keys),"/",len(keys),
                  "max exact sign lower on relaxation",max(answers[k][1] for k in keys),
                  flush=True)
            if t==F(1,2) and title!="cube":
                print("  worst corner (01,02,12 signs per triple)",worst,
                      "diagonal numerator / 10^7",diag.tolist(),flush=True)
```
