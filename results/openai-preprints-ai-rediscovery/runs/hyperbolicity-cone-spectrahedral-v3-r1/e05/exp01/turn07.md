```python
# Can the unpadded construction have exact pair contractions, PSD coefficients
# on all four off-face axes, and cubic contact at H simultaneously?
# Use the fixed tensor-scalar compressions of turn 6, but leave an independent
# skew-times-skew correction E_j for EACH off-face coefficient.
import itertools as it
import sympy as s
from sympy.polys.matrices import DomainMatrix

pairs = [tuple(range(2*i,2*i+2)) for i in range(4)]
bad = {frozenset(pairs[i]+pairs[j]) for i,j in it.combinations(range(4),2) if (i,j)!=(2,3)}
unit = [s.eye(3)[:,i] for i in range(3)]
b = unit+[s.ones(3,1)]
I2 = list(it.combinations(range(4),2))
ns = [unit[i] if j==3 else unit[i]-unit[j] for i,j in I2]
E = s.Matrix([[1,-1,0,0],[0,0,1,-1],[1,1,-1,-1]])
for H in [pairs[0]+pairs[1],pairs[0]+pairs[2]]:
    O = sorted(set(range(8))-set(H))
    def ok(I,J):
        return frozenset([H[i] for i in I]+[O[j] for j in J]) not in bad
    def W(z):
        S,u,v = z[0]+z[1],z[0]-z[1],z[2]-z[3]
        if H==pairs[0]+pairs[1]:
            T=s.Matrix([[S,0,0,0],[0,S,0,0],[0,0,u,v]])
        else:
            T=s.Matrix([[S,v,0,0,0,0],[0,0,S,0,0,0],[0,0,0,u,S,v]])
        Z=E.T*s.diag(s.Rational(1,2),s.Rational(1,2),s.Rational(1,4))*T
        return Z[:3,:]-s.ones(3,1)*Z[3,:]
    G=s.eye(4) if H==pairs[0]+pairs[1] else s.diag(3,1,4,4,1,3)/4
    d=G.rows
    Ws=[W(s.eye(4)[:,j]-s.ones(4,1)/4) for j in range(4)]
    Ms=[w*G*w.T for w in Ws] # M(e_j)=K(e_j) since Q(e_j)=0
    cols=list(it.product(range(4),it.combinations(range(3),2),it.combinations(range(d),2)))
    ncols=len(cols)
    rows=[]
    for j,w in enumerate(Ws):
        v=(w*G).reshape(3*d,1)
        base=s.kronecker_product(Ms[j],G)-v*v.T
        for n in ns:
            x=s.kronecker_product(n,w.T*n)
            # If S_j is PSD, x^T S_j x=0 implies S_j x=0.
            assert (x.T*base*x)[0]==0
            L=s.MutableSparseMatrix(3*d,ncols,{})
            for h,(o,(i,k),(a,c)) in enumerate(cols):
                if o!=j: continue
                L[i*d+a,h]=x[k*d+c]
                L[k*d+c,h]=x[i*d+a]
                L[i*d+c,h]=-x[k*d+a]
                L[k*d+a,h]=-x[i*d+c]
            rows.extend(L.row_join(-base*x).tolist())
    axis_count=len(rows)
    for h in range(4):
        f=[1+int(i==h) for i in range(4)]
        B=sum((f[i]*b[i]*b[i].T for i in range(4)),s.zeros(3))
        J=B.adjugate()
        for a,b0,c in it.product(range(4),repeat=3):
            if a+b0+c!=3: continue
            z=(a,b0,c,-3)
            w=W(z)
            K=w*G*w.T
            D=J*w
            M=sum((z[j]*Ms[j] for j in range(4)),s.zeros(3))
            p3=sum(f[i]*s.prod(z[j] for j in T) for i in range(4)
                   for T in it.combinations(range(4),3) if ok((i,),T))
            row=[2*z[o]*(D[i,a]*D[k,c]-D[i,c]*D[k,a]) for o,(i,k),(a,c) in cols]
            rhs=B.det()*p3+(J*M).trace()*(J*K).trace()-(J*M*J*K).trace()
            rows.append(row+[rhs])
    def ranks(rr):
        A=DomainMatrix.from_Matrix(s.SparseMatrix(rr),fmt='sparse')
        _,_,p=A.rref_den()
        return (len(p)-int(ncols in p),len(p))
    print(H,'unknowns',ncols,'(coefficient,augmented) ranks: axes',ranks(rows[:axis_count]),
          'cubic',ranks(rows[axis_count:]),'joint',ranks(rows))
```
