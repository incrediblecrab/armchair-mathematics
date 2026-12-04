```python
import itertools as it
import sympy as S
from sympy.polys.matrices import DomainMatrix as DM

# At each root of u(u-4)^2=4 the 7-pencil has a common kernel.
# Compress before taking complementary minors: both split axes now
# have rank 3, so every bivector in the axis range is decomposable.
data = [
 [(1,1,0,2),(1,4,2,0),(1,5,2,0),(1,6,2,1),(4,4,8,0),(4,5,8,-4),(4,6,8,0),(5,5,8,0),(5,6,8,-4),(6,6,10,0)],
 [(0,0,0,2),(0,2,2,0),(0,3,2,0),(0,6,2,1),(2,2,8,0),(2,3,8,-4),(2,6,8,0),(3,3,8,0),(3,6,8,-4),(6,6,10,0)],
 [(0,0,-2,8),(0,1,-2,7),(0,3,0,4),(0,5,0,4),(0,6,-2,8),(1,1,-2,8),(1,3,0,4),(1,5,0,4),(1,6,-2,8),(3,3,8,0),(3,5,8,0),(3,6,0,4),(5,5,8,0),(5,6,0,4),(6,6,0,8)],
 [(0,0,-2,8),(0,1,-2,7),(0,2,0,4),(0,4,0,4),(0,6,-2,16),(1,1,-2,8),(1,2,0,4),(1,4,0,4),(1,6,-2,16),(2,2,8,0),(2,4,8,0),(2,6,16,4),(4,4,8,0),(4,6,16,4),(6,6,32,24)]
]
u = S.symbols("u")
f = S.Poly(u*(u-4)**2-4,u)
K = S.QQ.alg_field_from_poly(f)
def expr(v):
    return sum(S.Rational(c)*u**i for i,c in enumerate(reversed(v.to_list())))
def mat(rows):
    return DM(rows,(len(rows),len(rows[0])),K)
A = []
for entries in data:
    h = [[K.zero for j in range(6)] for i in range(6)]
    for i,j,b,m in entries:
        if j<6:
            h[i][j] = h[j][i] = K.convert(b)+K.convert(m)*K.unit
    A.append(mat(h))
def pencil(y):
    return sum((H*K.convert(v) for H,v in zip(A,y)),DM.zeros((6,6),K).to_dense())
def p(y):
    return (y[0]*y[1])**2 + 4*sum(y)*sum(a*b*c for a,b,c in it.combinations(y,3))
ys = [(1,1,1,1),(1,2,1,1),(2,1,1,1),(1,1,2,1),(1,1,1,2),
      (1,2,3,4),(3,1,4,2),(2,3,1,4),(2,5,4,1),(4,3,2,1),
      (1,4,2,3),(3,2,5,4),(5,1,3,2)]
# Identify which real embeddings can give a definite starting pencil
# using exact signs of leading principal minors at each real root.
roots = S.polys.polytools.intervals(f,eps=S.Rational(1,10**9))
E = pencil((1,1,0,0))
for (l,r),_ in roots:
    signs = []
    for j in range(1,7):
        h = S.Poly(expr(E.extract(list(range(j)),list(range(j))).det()),u)
        assert not h.is_zero and h.count_roots(l,r)==0
        signs.append(S.sign(h.eval((l+r)/2)))
    print("root in",(float(l),float(r)),"E leading signs",signs)

for k in (0,2):
    # A range basis with no algebraic denominators.
    basis = ([1,4,5] if k==0 else [0,1,3])
    rr = [[K.convert(int(i==b or (k==2 and i==5 and b==3))) for b in basis] for i in range(6)]
    R = mat(rr)
    assert A[k].rank()==3 and R.hstack(A[k]).rank()==3
    wedge = list(it.combinations(range(3),2))
    sym = list(it.combinations_with_replacement(range(3),2))
    eq = []
    for y in ys:
        L = pencil(y)
        G = (R.transpose()*L.inv()*R).to_list()
        a = (y[1]**2+4*(y[1]*y[2]+y[1]*y[3]+y[2]*y[3]) if k==0
             else 4*(y[0]*y[1]+(y[0]+y[1])*y[3]))
        row = []
        for i,j in sym:
            b,c = wedge[i]
            d,e = wedge[j]
            row.append(K.convert(p(y)*(1 if i==j else 2))*(G[b][d]*G[c][e]-G[b][e]*G[c][d]))
        eq.append(row+[K.convert(a)])
    M = mat(eq)
    J = list(M.transpose().rref()[1])
    red,piv = M.rref()
    print("split",k,"coefficient rank",M.extract(list(range(len(eq))),list(range(6))).rank(),
          "augmented rank",len(piv),"independent nodes",[ys[i] for i in J])
    if 6 in piv:
        print("inconsistent over every embedding")
    elif len(piv)==6:
        Z = [[K.zero for j in range(3)] for i in range(3)]
        for row,(i,j) in zip(red.to_list(),sym):
            Z[i][j]=Z[j][i]=row[-1]
        print("unique Gram",[[expr(v) for v in row] for row in Z],"rank",mat(Z).rank())
    else:
        print("parametric RREF",[[expr(v) for v in row] for row in red.to_list()[:len(piv)]])
```
