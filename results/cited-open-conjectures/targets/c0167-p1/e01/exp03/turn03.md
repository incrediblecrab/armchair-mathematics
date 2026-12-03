```python
import sympy as s

x = s.Symbol("x")
def cp(M):
    return s.Poly(M.charpoly(x).as_expr(), x)

def verify(family, v, p, r, a, b):
    squares = {i*i % v for i in range(1, v)}
    def incident(i, j):
        i, j = int(i), int(j)
        if family == "binary":
            return ((i+1) & (j+1)).bit_count() % 2
        return int((i-j) % v in squares)

    M = s.Matrix(v, v, incident)
    d = int(sum(M.row(0)))
    assert M*s.ones(v,1) == M.T*s.ones(v,1) == d*s.ones(v,1)
    X, Y, k = p*v, r*v, p*r
    sizes = [a,X,Y,b]
    Q = s.Matrix([[a-1,X,0,0],[a,0,r*d,0],[0,p*d,0,b],[0,0,Y,b-1]])
    A = s.zeros(sum(sizes))
    I,J,K,U = slice(0,a),slice(a,a+X),slice(a+X,a+X+Y),slice(a+X+Y,A.rows)
    A[I,I], A[U,U] = s.ones(a)-s.eye(a), s.ones(b)-s.eye(b)
    A[I,J], A[J,I] = s.ones(a,X), s.ones(X,a)
    A[K,U], A[U,K] = s.ones(Y,b), s.ones(b,Y)
    lift = s.kronecker_product(M,s.ones(p,r))
    A[J,K], A[K,J] = lift,lift.T

    # Remove exactly one constant singular pair from the port Gram polynomial.
    gram = s.Poly(cp(k*M*M.T).as_expr().subs(x,x**2),x)
    residual = gram.exquo(s.Poly(x*x-k*d*d,x)).as_expr()
    if family == "binary":
        modes = (x*x-s.Rational(k*d,2))**(v-1)
    else:
        modes = ((x*x-s.Rational(k*(v+1),4))**2-s.Rational(k*k*v,4))**((v-1)//2)
    assert s.Poly(residual-modes,x).is_zero
    expected = cp(Q).as_expr()*(x+1)**(a+b-2)*x**(X+Y-2*v)*residual
    assert cp(A) == s.Poly(expected,x)

    degrees = list(A*s.ones(A.rows,1))
    D = list(Q*s.ones(4,1))
    assert degrees == [z for z,n in zip(D,sizes) for _ in range(n)]
    R = sum(1/s.sqrt(degrees[i]*degrees[j]) for i in range(A.rows)
            for j in range(i) if A[i,j])
    RQ = sum(sizes[i]*Q[i,j]/s.sqrt(D[i]*D[j])
             for i in range(4) for j in range(4))/2
    assert s.simplify(R-RQ) == 0
    print((family,v,p,r,a,b), "full spectrum and R verified;",
          "R =", s.simplify(R), "; port residual =", s.factor(residual))

for pars in [("binary",3,2,3,4,2), ("binary",7,1,2,2,3),
             ("Paley",5,1,2,2,3), ("Paley",13,1,1,3,2),
             ("binary",1,1,2,2,3), ("binary",1,1,1,1,4)]:
    verify(*pars)

# Exact trace certificates: q1=L, q4=-2-z, phi(u)=u(u+1).
L,t,q2,q3,z,B = s.symbols("L t q2 q3 z B")
phi = lambda u: u*(u+1)
H = s.Rational(1,2)
base = L-t-1+phi(-2-z)+B
for name,deficit,cert in [
    ("quotient", base+phi(q3),
     L-t+s.Rational(3,4)+z*(z+3)+(q3+H)**2+B),
    ("nonconstant", base+phi(q2)+phi(q3)+phi(-t),
     L-t+s.Rational(1,4)+z*(z+3)+(q2+H)**2+(q3+H)**2+(t-H)**2+B)]:
    assert s.expand(deficit-cert) == 0
    print(name, "2m-L^2-(t+1)^2 =", cert)

# h=1: induced subgraphs used to bound the smallest eigenvalue.
claw = s.Matrix([[0,1,1,1],[1,0,0,0],[1,0,0,0],[1,0,0,0]])
def bridge(a,b):
    return s.Matrix([[a-1,1,0,0],[a,0,1,0],[0,1,0,b],[0,0,1,b-1]])
for name,P in [("claw",cp(claw)),("two bridged triangles quotient",cp(bridge(2,2))),
               ("P4",cp(bridge(1,1)))]:
    print(name, s.factor(P.as_expr()))
gold = (1+s.sqrt(5))/2
assert s.simplify(phi(-gold)) == 1
assert s.simplify(-1+phi(-s.sqrt(3))-H**2) == s.Rational(7,4)-s.sqrt(3)
assert 7**2 > 3*4**2

# The tight binary subfamily is regular. Its even/odd quotient blocks
# have port diagonals +2/-2, respectively.
a = s.Symbol("a", positive=True, integer=True)
Q = s.Matrix([[a-1,3,0,0],[a,0,2,0],[0,2,0,a],[0,0,3,a-1]])
odd = s.Matrix([[a-1,3],[a,-2]])
even = s.Matrix([[a-1,3],[a,2]])
assert cp(Q) == cp(odd)*cp(even)
rad = a*a+14*a+1
todd = (a-3+s.sqrt(rad))/2
assert s.simplify(cp(odd).as_expr().subs(x,todd)) == 0
assert s.expand((a+7)**2-rad) == 48
print("binary v=3, p=r=1, b=a: even =", s.factor(cp(even).as_expr()),
      "; odd =", cp(odd).as_expr(),
      "; R-1-lambda2 = 24/(a+7+sqrt(a^2+14*a+1))")
```
