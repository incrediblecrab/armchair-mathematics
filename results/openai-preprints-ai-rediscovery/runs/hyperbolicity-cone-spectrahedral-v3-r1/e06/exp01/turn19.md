```python
import itertools as it
import sympy as S
from sympy.polys.matrices import DomainMatrix as DM

# A double root gives a smaller necessary test than coefficient matching.
# Write A=A_k=B², B PSD. From the positive-base asymptotic at s=infinity,
# the update has the form i B(v w^T-w v^T)B, with v,w orthonormal in im B.
# At Y=L(y) with p(y+s e_k)=a*s², a != 0, and h(y) != 0,
# ker Y has dimension two: A is positive definite on ker Y (otherwise
# the whole line has a common kernel), so nullity equals order of det.
# For V a basis of ker Y, s B(Y+sA)^(-1)B tends to the orthogonal
# projection onto im(BV), by Schur complementation. The projected area
# of v,w must have square 1 since s²*a/p(y+s e_k)=1. Consequently
# the update plane in physical coordinates is EXACTLY im(A V).
# Compare these planes at two double roots for each inequivalent split.
u = S.symbols("u")
data = [
 [(1,1,0,2),(1,4,2,0),(1,5,2,0),(1,6,2,1),(4,4,8,0),(4,5,8,-4),(4,6,8,0),(5,5,8,0),(5,6,8,-4),(6,6,10,0)],
 [(0,0,0,2),(0,2,2,0),(0,3,2,0),(0,6,2,1),(2,2,8,0),(2,3,8,-4),(2,6,8,0),(3,3,8,0),(3,6,8,-4),(6,6,10,0)],
 [(0,0,-2,8),(0,1,-2,7),(0,3,0,4),(0,5,0,4),(0,6,-2,8),(1,1,-2,8),(1,3,0,4),(1,5,0,4),(1,6,-2,8),(3,3,8,0),(3,5,8,0),(3,6,0,4),(5,5,8,0),(5,6,0,4),(6,6,0,8)],
 [(0,0,-2,8),(0,1,-2,7),(0,2,0,4),(0,4,0,4),(0,6,-2,16),(1,1,-2,8),(1,2,0,4),(1,4,0,4),(1,6,-2,16),(2,2,8,0),(2,4,8,0),(2,6,16,4),(4,4,8,0),(4,6,16,4),(6,6,32,24)]
]
A = [S.zeros(7) for _ in data]
for H, entries in zip(A,data):
    for i,j,b,m in entries:
        H[i,j] = H[j,i] = b+m*u
def primitive(v):
    return v.applyfunc(lambda t:S.cancel(t/S.gcd_list(list(v))))
f = S.Poly(u*(u-4)**2-4,u)
K = S.QQ.alg_field_from_poly(f)
def fieldmat(H):
    return DM([[K.convert(H[i,j].subs(u,0)) + K.unit*K.convert(H[i,j].diff(u))
                for j in range(H.cols)] for i in range(H.rows)],H.shape,K)
for k,nodes in [(0,[(1,2),(1,3)]),(2,[(1,3),(0,3)])]:
    images, compressed = [], []
    for i,j in nodes:
        Y = A[i]-A[j]
        V = S.Matrix.hstack(*S.Matrix.vstack(Y.subs(u,0),Y.diff(u)).nullspace())
        if V.cols<2:
            V = S.Matrix.hstack(*(primitive(r.T) for r in
                                  (Y.to_DM().nullspace().to_Matrix()).tolist())) if False else \
                S.Matrix.hstack(*(primitive(r.T) for r in Y.to_DM().nullspace().to_Matrix().as_immutable().rowspace()))
        assert Y*V == S.zeros(7,V.cols) or (Y*V).applyfunc(S.expand).is_zero_matrix
        images.append(A[k]*V)
        print("split",k,"node",i,j,"kernel columns",V.T.tolist())
        Y6 = fieldmat(Y[:6,:6])
        A6 = fieldmat(A[k][:6,:6])
        V6 = Y6.nullspace().transpose()
        print("compressed cubic nullity, kernel-image rank:",V6.shape[1],(A6*V6).rank())
        compressed.append(A6*V6)
    H = S.Matrix.hstack(*images)
    minors = []
    for rows in it.combinations(range(7),3):
        for cols in it.combinations(range(H.cols),3):
            d = S.Poly(H.extract(rows,cols).det(),u)
            if not d.is_zero:
                minors.append((rows,cols,d))
    g = None
    for rows,cols,d in minors:
        h = d.monic() if g is None else g.gcd(d).monic()
        if g != h:
            print("certificate rows,cols,minor:",rows,cols,S.factor(d.as_expr()))
        g = h
        if g.degree()==0:
            break
    print("split",k,"plane-coincidence necessary gcd:",
          S.factor(g.as_expr()) if g is not None else "all minors zero",
          "compressed joined image rank:",compressed[0].hstack(compressed[1]).rank(),flush=True)
```
