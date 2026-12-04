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
for c,(k,i,j) in enumerate(cols):
    for a,b in {(i,j),(j,i)}:
        for t,v in fc[b]:
            q = list(t); q[k] += 1
            D[35*a+ex[tuple(q)],c] = v
for i in range(n):
    for t,v in S.Poly(p,*x).terms():
        D[35*i+ex[t],len(cols)+i] = -v
v = [0,0,-1,-1,1,1,0,0,0,1,-1]
for c,(k,i,j) in enumerate(cols):
    for a,b in {(i,j),(j,i)}:
        if v[b]:
            D[35*n+k*n+a,c] = v[b]
N = DM.from_Matrix(S.SparseMatrix(39*n,len(cols)+n,D)).nullspace().to_Matrix()
N = S.Matrix([list(row/S.gcd_list(list(row))) for row in (N.row(i) for i in range(N.rows))]).lll()
print("PSD-reduced parameter dimension",N.rows)

# If a PSD starting pencil has rank two on the split axis, its range
# area bivector is a candidate without solving a Pluecker system.
# Project the parameter space to that axis, then parametrize its
# smallest supported block by actual matrix entries. Test the rank-two
# condition exactly, including whether it forces the RHS vector g=0.
for k in (0,2):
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
    G = N[:,len(cols):].T
    # Parametrize the whole reduced pencil space, so RHS constraints
    # still apply when the projection has a kernel.
    T = E[I,:].col_join(S.eye(N.rows))
    T = T[list(T.T.rref()[1]),:]
    z = S.symbols("z:"+str(N.rows))
    w = T.inv()*S.Matrix(z)
    g = (G*w).applyfunc(S.expand)
    M = S.zeros(len(J))
    for (i,j),val in zip(ij,E*w):
        M[i,j]=M[j,i]=S.expand(val)
    print("axis",k,"range rows",J,"projection dimension",len(I),
          "independent entries",[ij[j] for j in I])
    print("axis block",M.tolist(),"rhs",list(g),flush=True)
    # Rank zero or one also included. Use homogeneous equations on the
    # projected variables only, not a division by a chosen pivot.
    tri = list(it.combinations(range(len(J)),3))
    minors = set()
    for I1,I2 in it.combinations_with_replacement(tri,2):
        f = S.Poly(M.extract(I1,I2).det(),*z[:len(I)],domain=S.QQ)
        if not f.is_zero: minors.add(f.monic().as_expr())
    print("distinct rank-two equations",len(minors),flush=True)
    gb = S.groebner(list(minors),*z[:len(I)],order="grevlex",domain=S.QQ)
    print("Groebner size",len(gb.polys))
    # If g is forced zero then LF=0 everywhere, hence no invertible
    # compression on which the projected cubic vector remains nonzero.
    for i,gi in enumerate(g):
        if not gi.free_symbols.issubset(set(z[:len(I)])): continue
        if gi==0: continue
        for e in [1,2,3,4,5,6]:
            if gb.reduce(gi**e)[1]==0:
                print("forced RHS zero entry",i,"power",e)
                break
    if len(gb.polys)<=30:
        print("factored basis",[S.factor(f.as_expr()) for f in gb.polys],flush=True)
```
