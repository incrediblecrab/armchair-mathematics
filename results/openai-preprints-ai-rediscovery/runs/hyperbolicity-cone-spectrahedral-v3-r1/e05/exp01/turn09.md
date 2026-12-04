```python
# For the 13-dimensional H=01 model the entire remaining freedom on each
# PSD axis is one Hodge-star coefficient. Compute the fourth-order Schur
# threshold, retaining all four parameters, and compare it to the quartic.
import itertools as it
import sympy as s

pairs = [tuple(range(2*i,2*i+2)) for i in range(4)]
bad = {frozenset(pairs[i]+pairs[j]) for i,j in it.combinations(range(4),2) if (i,j)!=(2,3)}
bases = [I for I in it.combinations(range(8),4) if frozenset(I) not in bad]
H,O = range(4),range(4,8)
bs = [s.eye(3)[:,i] for i in range(3)]+[s.ones(3,1)]
E = s.Matrix([[1,-1,0,0],[0,0,1,-1],[1,1,-1,-1]])
tau = s.symbols('t0:4')
wedgepairs = list(it.combinations(range(4),2))
star = s.Matrix(6,6,lambda i,j:s.LeviCivita(*(wedgepairs[i]+wedgepairs[j])))
assert star**2==s.eye(6)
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
        w[h//4,wedgepairs[k][0]]*int(h%4==wedgepairs[k][1])-
        w[h//4,wedgepairs[k][1]]*int(h%4==wedgepairs[k][0]))
    assert D.rank()==6
    vs.append(V)
    Cs.append(V*V.T+D.T*(s.eye(6)+tau[j]*star)*D)
def delta(f,z):
    B = sum((x*b*b.T for x,b in zip(f,bs)),s.zeros(3))
    J = s.kronecker_product(B.inv(),s.eye(4))
    v = sum((x*b for x,b in zip(z,vs)),s.zeros(12,1))
    C = sum((x*b for x,b in zip(z,Cs)),s.zeros(12))
    meanC = sum(Cs,s.zeros(12))/4
    q = J*v
    r = (q.T*v)[0]
    h = -s.expand((q.T*C*q)[0])
    Y,U = s.symbols('Y U')
    vals = list(f)+[U*x+Y/4 for x in z]
    p = s.Poly(sum(s.prod(vals[i] for i in I) for I in bases),U,Y)
    c = lambda a,b:p.coeff_monomial((a,b))
    assert c(1,0)==0 and c(0,0)==0
    assert s.expand(c(0,1)*r+c(2,0))==0
    assert s.expand(c(0,1)*h+c(3,0)+c(1,1)*r)==0
    kpoly = -(c(4,0)+c(2,1)*r+c(0,2)*r**2+c(1,1)*h)/c(0,1)
    cq = (C*q).applyfunc(s.expand)
    kschur = (cq.T*J*cq)[0]-r*(q.T*meanC*q)[0]
    return s.factor(kschur-kpoly)
f0 = (1,1,1,1)
for z in [(1,-1,0,0),(0,0,1,-1),(1,1,-1,-1),(1,-1,1,-1),(1,0,0,-1),
          (2,-1,-3,2)]:
    print('f = 1, z =',z,'pencil minus polynomial, fourth order:',delta(f0,z))
print('asymmetric f:',delta((1,2,3,4),(1,0,0,-1)))
```
