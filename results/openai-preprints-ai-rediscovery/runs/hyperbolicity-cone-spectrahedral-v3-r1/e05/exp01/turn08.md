```python
# The canonical PSD completion on an off-face axis is the Gram matrix of
# n tensor u -> (W_j^T n) wedge u, with feature metric G. Test its cubic
# contact, then correct it within the exact axis-kernel constraints.
import itertools as it
import sympy as s

pairs = [tuple(range(2*i,2*i+2)) for i in range(4)]
bad = {frozenset(pairs[i]+pairs[j]) for i,j in it.combinations(range(4),2) if (i,j)!=(2,3)}
unit = [s.eye(3)[:,i] for i in range(3)]
b = unit+[s.ones(3,1)]
ns = [unit[i] if j==3 else unit[i]-unit[j] for i,j in it.combinations(range(4),2)]
E = s.Matrix([[1,-1,0,0],[0,0,1,-1],[1,1,-1,-1]])

def inertia(M):
    pos = neg = 0
    while M.rows:
        k = next((i for i in range(M.rows) if M[i,i]),None)
        if k is None:
            ij = next(((i,j) for i,j in it.combinations(range(M.rows),2) if M[i,j]),None)
            if ij is None: break
            ids = list(ij)
            pos += 1
            neg += 1
        else:
            ids = [k]
            pos += int(bool(M[k,k]>0))
            neg += int(bool(M[k,k]<0))
        rest = [i for i in range(M.rows) if i not in ids]
        C = M.extract(rest,ids)
        M = M.extract(rest,rest)-C*M.extract(ids,ids).inv()*C.T
    return pos,neg,M.rows

for H in [pairs[0]+pairs[1],pairs[0]+pairs[2]]:
    O = sorted(set(range(8))-set(H))
    G = s.eye(4) if H==pairs[0]+pairs[1] else s.diag(3,1,4,4,1,3)/4
    d = G.rows
    def W(z):
        S,u,v = z[0]+z[1],z[0]-z[1],z[2]-z[3]
        T = (s.Matrix([[S,0,0,0],[0,S,0,0],[0,0,u,v]]) if d==4 else
             s.Matrix([[S,v,0,0,0,0],[0,0,S,0,0,0],[0,0,0,u,S,v]]))
        Z = E.T*s.diag(s.Rational(1,2),s.Rational(1,2),s.Rational(1,4))*T
        return Z[:3,:]-s.ones(3,1)*Z[3,:]
    Ws = [W(s.eye(4)[:,j]-s.ones(4,1)/4) for j in range(4)]
    Ms = [w*G*w.T for w in Ws]
    cols = list(it.product(it.combinations(range(3),2),it.combinations(range(d),2)))
    def minor(A,i,k,a,c):
        return A[i,a]*A[k,c]-A[i,c]*A[k,a]
    corrections = []
    for (i,k),(a,c) in cols:
        U = s.zeros(3*d)
        U[i*d+a,k*d+c] = U[k*d+c,i*d+a] = 1
        U[i*d+c,k*d+a] = U[k*d+a,i*d+c] = -1
        corrections.append(U)
    canon = []
    axisnull = []
    schur = []
    for j,w in enumerate(Ws):
        v = w*G
        g = s.Matrix([minor(v,i,k,a,c) for (i,k),(a,c) in cols])
        canon.append(g)
        S = s.kronecker_product(Ms[j],G)-v.reshape(3*d,1)*v.reshape(3*d,1).T
        S += sum((c*U for c,U in zip(g,corrections) if c),s.zeros(3*d))
        schur.append(S)
        X = s.Matrix.hstack(*(s.kronecker_product(n,w.T*n) for n in ns))
        assert S*X==s.zeros(3*d,6)
        D = s.Matrix.hstack(*[(U*X).reshape(18*d,1) for U in corrections])
        axisnull.append(s.Matrix.hstack(*D.nullspace()))
    P = s.diag(*axisnull)
    g = s.Matrix.vstack(*canon)
    rows,rhs = [],[]
    for h in range(4):
        f = [1+int(i==h) for i in range(4)]
        B = sum((f[i]*b[i]*b[i].T for i in range(4)),s.zeros(3))
        J = B.adjugate()
        for a,b0,c in it.product(range(4),repeat=3):
            if a+b0+c!=3: continue
            z = (a,b0,c,-3)
            w = W(z)
            D = J*w
            K = w*G*w.T
            M = sum((z[j]*Ms[j] for j in range(4)),s.zeros(3))
            p3 = sum(f[i]*s.prod(z[j] for j in T) for i in range(4)
                     for T in it.combinations(range(4),3)
                     if frozenset([H[i]]+[O[j] for j in T]) not in bad)
            rows.append([2*zz*minor(D,i,k,a,c) for zz in z for (i,k),(a,c) in cols])
            rhs.append(B.det()*p3+(J*M).trace()*(J*K).trace()-(J*M*J*K).trace())
    L = s.Matrix(rows)
    err = s.Matrix(rhs)-L*g
    print(H,'canonical wedge cubic contact:',err.is_zero_matrix,
          'first nonzero cubic residual:',next((x for x in err if x),0))
    A = L*P
    inds = list(A.T.rref()[1])
    if not inds:
        delta = s.zeros(P.rows,1)
    else:
        A0 = A[inds,:]
        Q = (P.T*P).inv()
        delta = P*Q*A0.T*(A0*Q*A0.T).inv()*err[inds,:]
    assert L*delta==err
    for j,S in enumerate(schur):
        coeff = delta[j*len(cols):(j+1)*len(cols),0]
        S1 = S+sum((c*U for c,U in zip(coeff,corrections) if c),s.zeros(3*d))
        print('  axis',O[j],'Schur inertia (+,-,0), wedge -> cubic-corrected:',
              inertia(S),'->',inertia(S1))
```
