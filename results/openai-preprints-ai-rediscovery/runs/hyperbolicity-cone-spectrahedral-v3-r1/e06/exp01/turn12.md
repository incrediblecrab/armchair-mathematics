```python
import itertools as it
import sympy as S
from sympy.polys.matrices import DomainMatrix as DM

# Test whether dropping the pair-swap symmetry of the real starting
# pencil gives additional update candidates on the SAME cubic space.
# In particular, if a definite pencil has rank(A_k)=2, whitening A_k
# and taking the area bivector of its range automatically gives the
# required update: the complementary minor is the leading s² coefficient.
x = S.symbols("x:4")
triples = [S.prod(t) for t in it.combinations(x,3)]
p = (x[0]*x[1])**2 + 4*sum(x)*sum(triples)
F = [x[0]**2*x[1],x[0]*x[1]**2] + [
    x[i]*x[j]*(x[i]+x[j]) for i,j in list(it.combinations(range(4),2))[1:]
] + triples
data = [
 [(1,1,2),(1,4,2),(1,5,2),(1,6,3),(4,4,8),(4,5,4),(4,6,8),(5,5,8),(5,6,4),(6,6,10)],
 [(0,0,2),(0,2,2),(0,3,2),(0,6,3),(2,2,8),(2,3,4),(2,6,8),(3,3,8),(3,6,4),(6,6,10)],
 [(0,0,6),(0,1,5),(0,3,4),(0,5,4),(0,6,6),(1,1,6),(1,3,4),(1,5,4),(1,6,6),(3,3,8),(3,5,8),(3,6,4),(5,5,8),(5,6,4),(6,6,8)],
 [(0,0,6),(0,1,5),(0,2,4),(0,4,4),(0,6,14),(1,1,6),(1,2,4),(1,4,4),(1,6,14),(2,2,8),(2,4,8),(2,6,20),(4,4,8),(4,6,20),(6,6,56)]
]
A = [S.zeros(7) for _ in data]
for H, entries in zip(A,data):
    for i,j,v in entries:
        H[i,j] = H[j,i] = v

# Recover the polynomial kernel-vector template from the known pencil.
powers = {e:i for i,e in enumerate(e for e in it.product(range(5),repeat=4) if sum(e)==4)}
def col(polys):
    return S.SparseMatrix(245,1,{(35*j+powers[e],0):v for j,f in enumerate(polys)
                                for e,v in S.Poly(f,*x).terms() if v})
def kernel(cols):
    N = DM.from_Matrix(S.SparseMatrix.hstack(*cols)).nullspace().to_Matrix()
    return [r/S.gcd_list(list(r)) for r in [N.row(i) for i in range(N.rows)]]
L = sum((v*H for v,H in zip(x,A)),S.zeros(7))
rhs = [col([-p if i==j else 0 for i in range(7)]) for j in range(7)]
ns = kernel([col([L[i,j]*f for i in range(7)]) for j in range(7) for f in F]+rhs)
print("kernel-vector space dimension:",len(ns))
assert ns
r = ns[0]
G = [S.factor(sum(r[j*11+i]*v for i,v in enumerate(F))) for j in range(7)]
print("cubic template:",G,"right-hand side:",list(r)[77:])
assert (L*S.Matrix(G)-p*S.Matrix(list(r)[77:])).applyfunc(S.expand)==S.zeros(7,1)

# All symmetric pencils sending this vector to a constant multiple
# (constant vector times p), without imposing either swap symmetry.
cols = [(k,i,j) for k in range(4) for i,j in it.combinations_with_replacement(range(7),2)]
def action(k,i,j):
    b = [0]*7
    b[i] = x[k]*G[j]
    b[j] = x[k]*G[i]
    return col(b)
bs = kernel([action(*c) for c in cols]+rhs)
print("unrestricted parameter dimension",len(bs),flush=True)
z = S.symbols("z:"+str(len(bs)))
B = [S.zeros(7) for _ in data]
for m,(k,i,j) in enumerate(cols):
    B[k][i,j]=B[k][j,i]=sum(t*r[m] for t,r in zip(z,bs))
for k in (0,2):
    H = B[k]
    colsH = H.to_DM().rref()[1]
    print("axis",k,"generic rank",len(colsH),"pivot indices",colsH)
    # A constant congruence down to the span of all possible images.
    span = S.Matrix.hstack(*(H.diff(t) for t in z))
    piv = list(span.T.rref()[1])
    D = H.extract(piv,piv)
    print("joint range dimension",len(piv),"axis block",D.tolist(),flush=True)
    if len(piv)<=5 and len(z)<=8:
        triplesI = list(it.combinations(range(len(piv)),3))
        minors = list({S.factor(D.extract(i,j).det()) for i,j in
                       it.combinations_with_replacement(triplesI,2)}-{S.Integer(0)})
        # First see if rank <=2 forces rank loss at the definite base
        # point, without using any PSD inequalities.
        base = B[0]+B[1]
        print("distinct nonzero 3-minors",len(minors))
        gb = S.groebner(minors,*z,order="grevlex",domain=S.QQ)
        print("Groebner size",len(gb.polys),flush=True)
        if len(z)<=5:
            det = base.det(method="domain-ge")
            rem = gb.reduce(det)[1]
            print("det(base) vanishes modulo 3-minors:",rem==0,flush=True)
```
