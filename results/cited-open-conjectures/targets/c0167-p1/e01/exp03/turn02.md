```python
import sympy as s

x, L, t, q2, q3, z, B = s.symbols("x L t q2 q3 z B", real=True)
phi = lambda u: u*(u+1)
H = s.Rational(1, 2)

# Write q4 = -2-z. Interlacing the middle two quotient cells gives
# q4 <= -d*sqrt(p*r) <= -2 whenever d >= 2.
# B is the sum of 2*s_i**2 over unused nonconstant eigenvalue pairs.
# Since tr(A)=0, sum phi(lambda_i)=2m. Zeros and clique -1's contribute zero.
base = L-t-1 + phi(-2-z) + B
certificates = {
    "t is the second quotient root": (
        base + phi(q3),
        L-t + s.Rational(3,4) + z*(z+3) + (q3+H)**2 + B),
    "t is a nonconstant port root, leaving its partner -t": (
        base + phi(q2) + phi(q3) + phi(-t),
        L-t + s.Rational(1,4) + z*(z+3)
        + (q2+H)**2 + (q3+H)**2 + (t-H)**2 + B)
}
for name, (trace_deficit, certificate) in certificates.items():
    assert s.expand(trace_deficit-certificate) == 0
    print(name, ": 2m-L^2-(t+1)^2 =", certificate)

def check_graph(family, v, p, r, a, b):
    squares = {i*i % v for i in range(1, v)}
    def incident(i, j):
        if family == "binary":
            return ((i+1) & (j+1)).bit_count() % 2
        return int((i-j) % v in squares)
    M = s.Matrix(v, v, incident)
    d = sum(M.row(0))
    assert M*s.ones(v,1) == M.T*s.ones(v,1) == d*s.ones(v,1)
    X, Y = p*v, r*v
    A = s.zeros(a+X+Y+b)
    left, right = slice(a,a+X), slice(a+X,a+X+Y)
    last = slice(a+X+Y,A.rows)
    A[:a,:a], A[last,last] = s.ones(a)-s.eye(a), s.ones(b)-s.eye(b)
    A[:a,left], A[left,:a] = s.ones(a,X), s.ones(X,a)
    A[right,last], A[last,right] = s.ones(Y,b), s.ones(b,Y)
    lift = s.kronecker_product(M,s.ones(p,r))
    A[left,right], A[right,left] = lift,lift.T
    Q = s.Matrix([[a-1,X,0,0],[a,0,r*d,0],[0,p*d,0,b],[0,0,Y,b-1]])
    gram = (M*M.T).charpoly(x).as_expr().subs(x,x*x/(p*r))*(p*r)**v
    residual = s.cancel(gram/(x*x-p*r*d*d))
    expected = Q.charpoly(x).as_expr()*(x+1)**(a+b-2)*x**(X+Y-2*v)*residual
    assert s.Poly(expected,x) == A.charpoly(x).as_poly()
    degrees = list(A*s.ones(A.rows,1))
    R = sum(1/s.sqrt(degrees[i]*degrees[j]) for i in range(A.rows)
            for j in range(i) if A[i,j])
    print("full adjacency factorization verified:", (family,v,p,r,a,b),
          "R =", s.simplify(R), "nonconstant pair polynomial =", s.factor(residual))

for pars in [("binary",3,2,3,4,2), ("binary",7,1,2,2,3),
             ("Paley",5,1,2,2,3), ("Paley",13,1,1,3,2),
             ("binary",1,1,2,2,3)]:
    check_graph(*pars)

# The h=1 case has no nonconstant label modes. Its tail apart from q3,q4
# consists of 0 and -1. An induced claw gives q4 <= -sqrt(3) if max(p,r)>=2.
# When p=r=1, equal cores of order >=2 contain two triangles joined by an edge.
def bridge_quotient(a,b):
    return s.Matrix([[a-1,1,0,0],[a,0,1,0],[0,1,0,b],[0,0,1,b-1]])
for a in (1,2):
    print("bridge quotient, equal cores", a, ":", s.factor(bridge_quotient(a,a).charpoly(x).as_expr()))
gap = s.simplify(-1 + phi(-s.sqrt(3)) - H**2)
assert gap == s.Rational(7,4)-s.sqrt(3) and gap.is_positive
print("h=1, q4 <= -sqrt(3): exact deficit above L-t is at least", gap)
```
