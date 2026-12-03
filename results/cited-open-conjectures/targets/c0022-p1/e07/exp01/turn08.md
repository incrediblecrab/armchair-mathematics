```python
import sympy as s
from fractions import Fraction as F
from math import prod

# Test a feasibility obstruction that also applies to primitive,
# nonbipartite graphs. Assume the Q-generator is E(theta_1), and write
# t=g2, beta=q+1/q, g_i=(1-w)q^(1-i)+w*q^(i-1). A hit needs w>0.
#
# Along a diameter geodesic, the first and last oriented edge vectors
# have squared norms 2(1-u1). Their inner product is
# 2*u_(d-1)-u_d-u_(d-2)=(1-u1)(g_d-g_(d-1)).
# Thus g_d-g_(d-1)<=2. One can use any shorter geodesic length l<=d.
q,w=s.symbols("q w", positive=True)
g=lambda i: (1-w)*q**(1-i)+w*q**(i-1)
def tmax(l):
    wu=s.solve(g(l)-g(l-1)-2,w)[0]
    return s.factor(g(2).subs(w,wu))
print("universal geodesic upper bounds on g2:")
for l in (5,6):
    print("l =",l,":",tmax(l))

# If theta1 is rational and its multiplicity m1<k, eta=1/t is an
# INTEGER. Indeed, project the k neighbor vectors perpendicular to the
# base vector. Their Gram matrix kills 1 by the eigenvector equation.
# Its rank <=m1-1<k-1 forces another null vector. On 1-perp the Gram
# matrix is (1-u2)I+(u1-u2)A_local, so -1-eta is a local eigenvalue.
# It is rational by t=(theta1+1)/b1, hence an algebraic integer in Q.
# The same filter applies whenever that local eigenvalue is attained.
#
# Strict growth gives eta<q. We can often put eta strictly above the
# largest integer below q as well, without any bound on k or m1.
x=s.symbols("x", nonnegative=True)
def pos(expr, start):
    num,den=s.fraction(s.factor(expr))
    coeff=[s.Poly(f.subs(q,start+x),x) for f in (num,den)]
    for p in coeff:
        assert min(p.coeffs())>0 and p.eval(0)>0
    return tuple(p.eval(0) for p in coeff)
for l,eta0,start in [(5,q-1,2), (6,q-1+1/q,s.Rational(5,2)),
                     (5,q-1+1/q,s.Rational(11,3))]:
    print("1 -",eta0,"* tmax(",l,") positive for q >=",start,
          "; shifted numerator/denominator constants:",
          pos(1-eta0*tmax(l),start))
# Consequences: integer q>=2 is excluded in all d>=5. Integer beta>=3
# is excluded in d>=6, and integer beta>=4 even in d=5. For beta=3
# we have q=(3+sqrt(5))/2>5/2; for beta>=4, q>=2+sqrt(3)>11/3.

# Exceptional d=5,beta=3: eta<q leaves eta=1,2. Check both the
# geodesic constraint and the actual failure margin, not just w>0.
for eta in (1,2):
    G=[F(1),F(1,eta)]
    for _ in range(3):
        G.append(3*G[-1]-G[-2])
    margin=9*G[3]-7*sum(G[:3])
    print("d=5 beta=3 eta",eta,"last edge increment",G[4]-G[3],
          "failure margin",margin)
    assert G[4]-G[3]>2 or margin<=0

# Realized primitive controls: Grassmann graphs J_q(N,d) on d-spaces,
# adjacent when their intersection has dimension d-1. Verify the full
# Schur path at the second adjacency eigenvalue, its multiplicity, the
# local spectral root, and the scores directly from intersection arrays.
def grass(Q,N,d):
    J=lambda j:(Q**j-1)//(Q-1)
    b=[Q**(2*i+1)*J(d-i)*J(N-d-i) for i in range(d)]+[0]
    c=[J(i)**2 for i in range(d+1)]
    k=b[0]
    eig=[Q**(j+1)*J(d-j)*J(N-d-j)-J(j) for j in range(d+1)]
    assert all(t>v for t,v in zip(eig,eig[1:]))
    shells=[1]
    for i in range(d):
        h,r=divmod(shells[-1]*b[i],c[i+1])
        assert r==0
        shells.append(h)
    U=[]
    for th in eig:
        row=[F(1),F(th,k)]
        for i in range(1,d):
            row.append(((th-k+b[i]+c[i])*row[i]-c[i]*row[-2])/b[i])
        assert (th-k+c[d])*row[d]==c[d]*row[d-1]
        U.append(row)
    for j in range(d+1):
        offdiag={h for h in range(d+1) if h!=j and
                 sum(n*t*y*v for n,t,y,v in zip(shells,U[1],U[j],U[h]))}
        assert offdiag=={h for h in (j-1,j+1) if 0<=h<=d}
    u=U[1]
    m=F(sum(shells))/sum(n*t*t for n,t in zip(shells,u))
    t=(u[1]-u[2])/(1-u[1])
    assert m==J(N)-1 and m<k and t==F(1,Q)
    assert (eig[1]+1)*Q==b[1]
    # Local graph is the Q-clique extension of the J(d)-by-J(N-d)
    # rook graph: its eigenvalue over the rook eigenvalue -2 is -Q-1.
    assert -1-1/t == Q*(-2)+(Q-1)
    R=[i*i*(1-u[1])/(1-u[i]) for i in range(1,d+1)]
    assert all(y>x for x,y in zip(R,R[1:]))
    return k,m,-1-1/t,R[-1]
for Q,N,d in [(2,10,5),(2,13,6),(3,11,5),(4,14,7)]:
    print("Grassmann",Q,N,d,"Q-order=decreasing; k,m1,local root,Rd =",
          *map(str,grass(Q,N,d)))
```
