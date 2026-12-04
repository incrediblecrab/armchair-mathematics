```python
# A common change to all four off-face top blocks does not change the cubic
# slope. Can it repair fourth contact of the 13-dimensional wedge family?
# Test on the complex null conic of the curvature at f=(1,1,1,1), where
# the contribution from every such mean change vanishes identically.
import itertools as it
import sympy as s

pairs = [tuple(range(2*i,2*i+2)) for i in range(4)]
bad = {frozenset(pairs[i]+pairs[j]) for i,j in it.combinations(range(4),2) if (i,j)!=(2,3)}
bases = [I for I in it.combinations(range(8),4) if frozenset(I) not in bad]
wp = list(it.combinations(range(4),2))
star = s.Matrix(6,6,lambda i,j:s.LeviCivita(*(wp[i]+wp[j])))
E = s.Matrix([[1,-1,0,0],[0,0,1,-1],[1,1,-1,-1]])
tau = s.symbols('t0:4')
def W(z):
    S,u,v = z[0]+z[1],z[0]-z[1],z[2]-z[3]
    T = s.Matrix([[S,0,0,0],[0,S,0,0],[0,0,u,v]])
    Z = E.T*s.diag(s.Rational(1,2),s.Rational(1,2),s.Rational(1,4))*T
    return Z[:3,:]-s.ones(3,1)*Z[3,:]
vs,Cs = [],[]
for j in range(4):
    w = W(s.eye(4)[:,j]-s.ones(4,1)/4)
    V = w.reshape(12,1)
    D = s.Matrix(6,12,lambda k,h:
        w[h//4,wp[k][0]]*int(h%4==wp[k][1])-w[h//4,wp[k][1]]*int(h%4==wp[k][0]))
    vs.append(V)
    Cs.append(V*V.T+D.T*(s.eye(6)+tau[j]*star)*D)
J = s.kronecker_product((s.eye(3)+s.ones(3)).inv(),s.eye(4))
eq = []
for m,n in [(1,0),(0,1),(1,1),(1,-1),(1,2),(1,-2),(2,1),(2,-1),(1,3)]:
    S,u,v = m*n,m*m-n*n,s.I*(m*m+n*n)
    z = [a/2 for a in map(s.sympify,(S+u,S-u,-S+v,-S-v))]
    w = sum((x*vj for x,vj in zip(z,vs)),s.zeros(12,1))
    C = sum((x*cj for x,cj in zip(z,Cs)),s.zeros(12))
    q = J*w
    assert (q.T*w)[0].expand()==0
    cq = (C*q).applyfunc(s.expand)
    Y,U = s.symbols('Y U')
    vals = [1]*4+[U*x+Y/4 for x in z]
    p = s.Poly(sum(s.prod(vals[i] for i in I) for I in bases),U,Y)
    c = lambda a,b:p.coeff_monomial((a,b))
    h = -c(3,0)/c(0,1)
    assert ((q.T*cq)[0]+h).expand()==0
    rem = ((cq.T*J*cq)[0]+(c(4,0)+c(1,1)*h)/c(0,1)).expand()
    eq.extend(a for a in (s.expand_complex(rem.xreplace({t:s.Symbol(str(t),real=True) for t in tau})).as_real_imag()) if a!=0)
    if (m,n) in [(1,0),(1,1)]:
        print((m,n),'null-conic fourth residual:',s.factor(rem,extension=s.I))
ts = tuple(s.Symbol(str(t),real=True) for t in tau)
print('Groebner basis over Q for the necessary null-conic equations:',
      list(s.groebner(eq,*ts,order='grevlex')))
```
