```python
import itertools as it
import sympy as S
from sympy.polys.matrices import DomainMatrix as DM

x = S.symbols("x:4")
F = [x[0]**2*x[1],x[0]*x[1]**2] + [
    x[i]*x[j]*(x[i]+x[j]) for i,j in list(it.combinations(range(4),2))[1:]
] + [S.prod(t) for t in it.combinations(x,3)]
p = (x[0]*x[1])**2 + 4*sum(x)*sum(F[-4:])
n = len(F)
cols = [(k,i,j) for k in range(4) for i,j in it.combinations_with_replacement(range(n),2)]
ex = {t:i for i,t in enumerate(t for t in it.product(range(5),repeat=4) if sum(t)==4)}
fc = [S.Poly(v,*x).terms() for v in F]
D = {}
v = [0,0,-1,-1,1,1,0,0,0,1,-1]
for c,(k,i,j) in enumerate(cols):
    for a,b in {(i,j),(j,i)}:
        for t,w in fc[b]:
            q = list(t); q[k] += 1
            D[35*a+ex[tuple(q)],c] = w
        if v[b]: D[35*n+k*n+a,c] = v[b]
for i in range(n):
    for t,w in S.Poly(p,*x).terms(): D[35*i+ex[t],len(cols)+i] = -w
N = DM.from_Matrix(S.SparseMatrix(39*n,len(cols)+n,D)).nullspace().to_Matrix()
N = S.Matrix([list(row/S.gcd_list(list(row))) for row in (N.row(i) for i in range(N.rows))]).lll()
for k in (2,0):
    bases = []
    for row in N.tolist():
        A = S.zeros(n)
        for (h,i,j),w in zip(cols,row):
            if k==h: A[i,j]=A[j,i]=w
        bases.append(A)
    J = list(S.Matrix.hstack(*bases).T.rref()[1])
    ij = list(it.combinations_with_replacement(range(len(J)),2))
    E = S.Matrix([[H[J[i],J[j]] for H in bases] for i,j in ij])
    I = list(E.T.rref()[1])
    T = E[I,:].col_join(S.eye(N.rows))
    T = T[list(T.T.rref()[1]),:]
    z = S.symbols("z:"+str(N.rows))
    w = T.inv()*S.Matrix(z)
    g = (N[:,len(cols):].T*w).applyfunc(S.expand)
    M = S.zeros(len(J))
    for (i,j),val in zip(ij,E*w): M[i,j]=M[j,i]=S.expand(val)
    print("axis",k,"pivot indices",J,"dimension",len(I),"rhs",list(g))
    if k==2: print("axis matrix",M.tolist(),flush=True)
    # Check individual pure cubes of necessary positive linear forms
    # directly in the span of the rank-two equations. No Groebner basis.
    zz = z[:len(I)]
    ring = S.QQ.poly_ring(*zz)
    Q = M.to_DM().convert_to(ring)
    tri = list(it.combinations(range(len(J)),3))
    polys = [Q.extract(i,j).det() for i,j in it.combinations_with_replacement(tri,2)]
    forms = list(M.diagonal())+[M.trace()]+[h for h in g if h.free_symbols.issubset(zz)]
    powers = [ring.convert(h)**3 for h in forms]
    mons = sorted(set().union(*(set(f.to_dict()) for f in polys+powers)))
    idx = {t:i for i,t in enumerate(mons)}
    def rows(fs):
        return DM.from_dok({(i,idx[t]):a for i,f in enumerate(fs) for t,a in f.to_dict().items()},
                           (len(fs),len(mons)),S.QQ)
    R,piv = rows(polys).rref()
    rem = rows(powers) - rows(powers).extract(list(range(len(powers))),list(piv))*R.extract(list(range(len(piv))),list(range(len(mons))))
    print("cubic span rank",len(piv),"of",len(mons),
          "forms forced zero by pure cubes",[str(h) for i,h in enumerate(forms)
             if rem.extract([i],list(range(len(mons)))).is_zero_matrix],flush=True)
```

