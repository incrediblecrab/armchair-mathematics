```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
from itertools import combinations, combinations_with_replacement
from fractions import Fraction as F
import math
import networkx as nx
import numpy as np
import sympy as sp

# Audit the equality boundary, where point searches for max min(U) are least
# reliable. w=b+e*z, with b the indicator of ANY triangle and z arbitrary
# nonnegative. Obtain exact first derivatives in all directions and the whole
# second variation on the first-order tangent face, by polarization.
codes=['I@UR|zeyW','IKNJlnYyW','IIe`}nj~?','I?LTMRo~w','I?LT]^u}W','IGL\\mrrzo','I@T|]ni{W','IKLT]Zr~?','IFHL]Zu}O','I@VfVe}vO','IHUuS~k{_','IB]leZRx_','I@R|uvi{W','I@VdUf|~_','I@Y]nfl}_','I@UmfZr~_','I@UmfVt~_','I@Um~Zr~?','I@UmfNx~_','I@UmfF|~_','I@U^F^u}_']
ts=np.arange(-3,5,dtype=np.int64)
V=sp.Matrix([[int(t)**k for k in range(8)] for t in ts]).inv()
den=math.lcm(*(int(x.q) for x in V))
iv=np.array(V*den,dtype=np.int64)
T0=9*972*3**4
assert T0==708588

def values(A,b,Z):
    # y=(nI+3M)Ab; M=A diag(w). Work with the polynomial numerator:
    # cert/(9hn^4) <= 4/9-U(3,0), h=<y,y>_w, Qk=<y,M^k y>_w.
    w=b+ts[:,None,None]*Z[None,:,:]
    n=w.sum(-1)
    M=A*w[...,None,:]; d=A@b
    y=n[...,None]*d+3*(M@d)
    wy=w*y; h=(wy*y).sum(-1)
    M2=M@M; M3=M2@M
    T2=np.trace(M2,axis1=-2,axis2=-1)
    T3=np.trace(M3,axis1=-2,axis2=-1)
    T4=(M2*M2.swapaxes(-1,-2)).sum((-2,-1))
    v2=(M2@y[...,None])[...,0]
    Q3=(w*v2*(M@y[...,None])[...,0]).sum(-1)
    Q4=(w*v2*v2).sum(-1)
    val=4*h*n**4-9*h*n*n*T2-54*n*(h*T3-Q3)-81*(h*T4-Q4)
    # Check the operations that convert integer evaluations to exact jets
    # cannot overflow int64. Use unbounded arithmetic for larger examples.
    if val.dtype==object or int(abs(val).max())*int(abs(iv).sum(1).max())>=2**62:
        coeff=iv.astype(object)@val.astype(object)
    else:
        coeff=iv@val
    assert (coeff%den==0).all()
    return coeff//den

triangles=linear=quadratic=0
for g,code in enumerate(codes):
    A=nx.to_numpy_array(nx.from_graph6_bytes(code.encode()),dtype=np.int64)
    I=np.eye(10,dtype=np.int64)
    for tri in combinations(range(10),3):
        if not all(A[i,j] for i,j in combinations(tri,2)):continue
        triangles+=1;b=I[list(tri)].sum(0);d=A@b
        good=np.flatnonzero(d==2)
        assert np.any(d<2) and d.max()==2
        # Singles suffice for the linear form; singles and pair sums recover
        # every entry of the quadratic form on the compatible subspace.
        Z=np.array([*I,*(I[i]+I[j] for i,j in combinations(good,2))])
        c=values(A,b,Z)
        assert not c[0].any()
        assert np.all(c[1]*27==2*T0*(Z@(4-d*d)))
        linear+=10
        color=np.array([next(j for j,i in enumerate(tri) if not A[h,i])
                        for h in good])
        C=np.eye(3,dtype=np.int64)[color]
        E=((color[:,None]!=color)&(A[np.ix_(good,good)]==0)).astype(np.int64)
        tangent=np.flatnonzero(Z[:,d!=2].sum(1)==0)
        z=Z[tangent][:,good]
        part=z@C
        # sum (3*a_i-sum a)^2 = 9 times squared part imbalance;
        # delta counts missing cross edges in ordered-pair mass.
        imb=((3*part-part.sum(1,keepdims=True))**2).sum(1)
        delta=((z@E)*z).sum(1)
        pred=T0*(5*imb+27*delta)
        if not np.all(c[2,tangent]*729==pred):
            j=next(j for j,x in enumerate(c[2,tangent]*729-pred) if x)
            print("SECOND-JET DISCREPANCY:",g,tri,z[j].tolist(),
                  F(int(c[2,tangent[j]]),T0),"imb",imb[j],"delta",delta[j],flush=True)
            raise SystemExit
        quadratic+=len(tangent)
print("All identities verified:",triangles,"heavy triangles;",linear,
      "linear tests;",quadratic,"tangent quadratic polarization tests.")
print("Normalized first coefficient: 2 sum_i (4-d_i^2) z_i / 27.")
print("On its zero face, normalized second coefficient:",
      "5 sum_c (3*a_c-sum(a))^2 / 729 + ordered missing cross mass / 27.")

# Obtain a small explicit nonasymptotic family certificate from the same
# polynomial, with ten distinct weights and no cutoff on max/min.
g=6;A=nx.to_numpy_array(nx.from_graph6_bytes(codes[g].encode()),dtype=np.int64)
tri=next(s for s in combinations(range(10),3) if all(A[i,j] for i,j in combinations(s,2)))
b=np.eye(10,dtype=int)[list(tri)].sum(0)
z=np.arange(1,11,dtype=object)
c=list(map(int,values(A.astype(object),b.astype(object),z[None,:])[:,0]))
p=sp.symbols("t")
raw=sum(v*p**(7-k) for k,v in enumerate(c))
t0=1
while not all(v>=0 for v in sp.Poly(raw.subs(p,p+t0),p).all_coeffs()): t0+=1
print("core",codes[g],"triangle",tri,"w_i=t*b_i+(i+1), cert positive for integer t >=",t0)
print("raw cleared gap coefficients in DESCENDING powers of (t-t0):",
      list(map(int,sp.Poly(raw.subs(p,p+t0),p).all_coeffs())))
```
