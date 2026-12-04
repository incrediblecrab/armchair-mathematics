```python
# Impose cubic contact while fixing the entire compression of the slope C(z)
# on n tensor feature-space for EVERY n, not only the six pair contractions.
import itertools as it
import sympy as s
from sympy.polys.matrices import DomainMatrix

pairs = [tuple(range(2*i,2*i+2)) for i in range(4)]
bad = {frozenset(pairs[i]+pairs[j]) for i,j in it.combinations(range(4),2) if (i,j)!=(2,3)}
zvar = s.symbols('a b c')
z = (*zvar,-sum(zvar))
Y = s.Symbol('Y')
y = [u+Y/4 for u in z]
E = s.Matrix([[1,-1,0,0],[0,0,1,-1],[1,1,-1,-1]])
b = [s.eye(3)[:,i] for i in range(3)] + [s.ones(3,1)]
I2 = list(it.combinations(range(4),2))
mons = [m for m in it.product(range(4),repeat=3) if sum(m)==3]

for H in [pairs[0]+pairs[1],pairs[0]+pairs[2]]:
    O = sorted(set(range(8))-set(H))
    def ok(I,J):
        return frozenset([H[i] for i in I]+[O[j] for j in J]) not in bad
    S,u,v = z[0]+z[1],z[0]-z[1],z[2]-z[3]
    if H == pairs[0]+pairs[1]:
        T,G = s.Matrix([[S,0,0,0],[0,S,0,0],[0,0,u,v]]),s.eye(4)
    else:
        T,G = s.Matrix([[S,v,0,0,0,0],[0,0,S,0,0,0],[0,0,0,u,S,v]]),s.diag(3,1,4,4,1,3)/4
    Z = E.T*s.diag(s.Rational(1,2),s.Rational(1,2),s.Rational(1,4))*T
    W = Z[:3,:]-s.ones(3,1)*Z[3,:]
    K = W*G*W.T
    Q = {(k,l):sum(y[i]*y[j] for i,j in I2 if ok(set(range(4))-{k,l},(i,j)))
         for k,l in I2}
    Qmat = s.Matrix(3,3,lambda i,j: Q[i,3] if i==j else
                    (Q[i,3]+Q[j,3]-Q[min(i,j),max(i,j)])/2)
    M = (Qmat+K).applyfunc(lambda a:s.cancel(a/Y))
    Mz = M.subs(Y,0)
    P3 = [sum(s.prod(z[j] for j in J) for J in it.combinations(range(4),3)
              if ok((i,),J)) for i in range(4)]
    cols = list(it.product(it.combinations(range(3),2),it.combinations(range(G.rows),2),range(3)))
    def coeff(g):
        p = s.Poly(g,*zvar)
        return [p.coeff_monomial(m) for m in mons]
    eq = []
    # After division by det B every equation is LINEAR in f:
    # the cross terms use 2x2 minors of adj(B), and
    # tr(JM)tr(JK)-tr(JMJK) is a contraction of the same minors.
    for h in range(4):
        f = [1+int(i==h) for i in range(4)]
        B = sum((f[i]*b[i]*b[i].T for i in range(4)),s.zeros(3))
        J = B.adjugate()
        D = (J*W).applyfunc(s.expand)
        rhs = sum(f[i]*P3[i] for i in range(4)) + (
            (J*Mz).trace()*(J*K).trace()-(J*Mz*J*K).trace())/B.det()
        row = []
        for (i,j),(k,l),r in cols:
            row.append(coeff(2*zvar[r]*(D[i,k]*D[j,l]-D[i,l]*D[j,k])/B.det()))
        eq += list(zip(*[ *row, coeff(rhs) ]))
    A = s.Matrix(eq)
    red,den,piv = DomainMatrix.from_Matrix(A,fmt='sparse').rref_den()
    feasible = len(cols) not in piv
    print(H,'all rank-two compressions fixed; cubic contact:',feasible,
          'linear rank',len(piv)-int(not feasible))
    if feasible:
        sol = s.zeros(len(cols),1)
        for i,j in enumerate(piv):
            sol[j] = red.to_Matrix()[i,-1]/int(den)
        assert A[:,:-1]*sol == A[:,-1]
        print('nonzero coefficients ((range indices),(feature indices),tangent index),value:',
              [(cols[i],x) for i,x in enumerate(sol) if x])
```
