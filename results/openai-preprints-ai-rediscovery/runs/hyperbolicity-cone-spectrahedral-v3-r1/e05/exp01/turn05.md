```python
# A pencil containing the cone and attaining its second-order threshold must
# also match the cubic coefficient: the error cannot change sign under s -> -s.
# Keep the B and V of turn 2, but allow *every* symmetric range-range tangent
# block C(y). Test the resulting linear equations, including the residues with
# f_i^2, which survive on contraction to a single supported coordinate.
import itertools as it
from collections import defaultdict
import sympy as sp
from sympy.polys.matrices import DomainMatrix

pairs = [tuple(range(2*i, 2*i+2)) for i in range(4)]
bad = {frozenset(pairs[i]+pairs[j]) for i,j in it.combinations(range(4),2) if (i,j)!=(2,3)}
bases = set(map(frozenset,it.combinations(range(8),4))) - bad
I2 = list(it.combinations(range(4),2))
I3 = list(it.combinations(range(4),3))
ys = sp.symbols('a b c')
y = (*ys,-sum(ys))

for H in [pairs[0]+pairs[1],pairs[0]+pairs[2]]:
    O = sorted(set(range(8))-set(H))
    def allowed(I,J):
        return frozenset([H[i] for i in I]+[O[j] for j in J]) in bases

    # Take x_H=f and x_O=s*y+(Y/4)*1, with Y=s²r+s³k+...
    # p=0 gives r=N/e3 and -e3²*k=e3*P3+N*A1.
    # Here A1 is the coefficient of sY, P3 that of s³, and N=-[s²]p at Y=0.
    N = {I:-sum(y[j]*y[k] for j,k in I2 if allowed(I,(j,k))) for I in I2}
    A4 = {I:sum(y[j]+y[k] for j,k in I2 if allowed(I,(j,k))) for I in I2}
    P3 = [sum(sp.prod(y[j] for j in J) for J in I3 if allowed((i,),J)) for i in range(4)]
    rhs = defaultdict(int)
    for I,J in it.product(I2,repeat=2):
        rhs[tuple(sorted(I+J))] += N[I]*A4[J]
    for I,i in it.product(I3,range(4)):
        rhs[tuple(sorted(I+(i,)))] += 4*P3[i]

    # q = (adj(B) tensor I) vec(2W); constant feature scalings are
    # invertible and absorbed in the unknown C. Need qᵀ C(y) q = 4*(-e3²*k).
    S,u,v = y[0]+y[1], y[0]-y[1], y[2]-y[3]
    if H == pairs[0]+pairs[1]:
        t1,t2,t3 = [sp.Matrix([*r]) for r in [(S,0,0,0),(0,S,0,0),(0,0,u,v)]]
    else:
        t1,t2,t3 = [sp.Matrix([*r]) for r in [(S,v,0,0,0,0),(0,0,S,0,0,0),(0,0,0,u,S,v)]]
    W2 = sp.Matrix.hstack(t1+t2+t3,-t1+t2+t3,2*t2).T
    m = 3*len(t1)
    q = {}
    for I in I2:
        k,l = sorted(set(range(4))-set(I))
        n = sp.eye(3)[:,k] if l==3 else sp.eye(3)[:,k]-sp.eye(3)[:,l]
        qi = (n*n.T*W2).reshape(m,1)
        q[I] = [(a,r,int(qi[a].expand().coeff(ys[r]))) for a in range(m)
                for r in range(3) if qi[a].expand().coeff(ys[r])]

    rowkeys = list(it.product(sorted(rhs),it.combinations_with_replacement(range(3),3)))
    rows = {k:i for i,k in enumerate(rowkeys)}
    cols = {k:i for i,k in enumerate((a,b,l) for a,b in
            it.combinations_with_replacement(range(m),2) for l in range(3))}
    data = defaultdict(int)
    for I,J in it.product(I2,repeat=2):
        F = tuple(sorted(I+J))
        for a,r,ar in q[I]:
            for b,s,bs in q[J]:
                for l in range(3):
                    data[rows[F,tuple(sorted((r,s,l)))],cols[min(a,b),max(a,b),l]] += ar*bs
    for F,g in rhs.items():
        for ex,c in sp.Poly(g,*ys).terms():
            if c:
                mon = tuple(j for j in range(3) for _ in range(ex[j]))
                data[rows[F,mon],len(cols)] = int(c)
    M = sp.SparseMatrix(len(rows),len(cols)+1,{k:v for k,v in data.items() if v})
    def test(mat):
        red,den,piv = DomainMatrix.from_Matrix(mat,fmt='sparse').rref_den()
        consistent = len(cols) not in piv
        if consistent:
            X = sp.zeros(len(cols),1)
            R = red.to_Matrix()
            for i,j in enumerate(piv):
                X[j] = R[i,-1]/int(den)
            assert mat[:,:-1]*X == mat[:,-1]
        return len(piv)-int(not consistent),consistent
    print('H',H,'unknowns',len(cols),'equations',len(rows),
          '(rank, cubic contact feasible)',test(M))
    for i in [0,2]:
        selected = [k for k,(F,mon) in enumerate(rowkeys) if F.count(i)==2]
        print('  f_%d^2 residue alone'%i,test(M.extract(selected,range(M.cols))))
```
