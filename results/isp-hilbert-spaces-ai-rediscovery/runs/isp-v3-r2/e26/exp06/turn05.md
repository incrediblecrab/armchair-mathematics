```python
import sympy as s
from math import comb

# Singular pair of the even-to-odd path incidence matrix. The flag is
# ordered by increasing eigenvalue, with -t encountered before +t.
a, b, t = s.symbols("a b t", positive=True)
A = s.Matrix([[0, t], [t, 0]])
D = s.diag(a, b)
C = D*A*D.inv()
U = s.Matrix([[a, b], [-b, a]]) / s.sqrt(a*a + b*b)
I = s.eye(2)
J = s.diag(1, -1)
h = (b*b - a*a)/(a*a + b*b)
k = 2*a*b/(a*a + b*b)
def checkzero(M):
    assert M.applyfunc(s.factor) == s.zeros(*M.shape)
checkzero(U.T*U - I)
checkzero(U.T*C*U - t*s.Matrix([[-1, a/b-b/a], [0, 1]]))
G = U*s.diag((2-t)/4, (2+t)/4)*U.T
checkzero(G - (2*I + h*t*J + k*A)/4)
checkzero((4*G-2*I)**2 - A**2)
print("Schur pair and monotone weight identities: exact, symbolic a,b,t>0")

# At a=1,b=2 the |A| term preserves parity. Approximate |A| by
# p_m(A) = 2*(I - sum_{j=1}^m c_j*(I-A^2/4)^j).
# Test the fixed pin, bandwidth and uniform-error coefficient exactly.
def c(j):
    return s.Rational(comb(2*j,j), (2*j-1)*4**j)
for n in (2, 5, 12, 19):
    A = s.zeros(n)
    for i in range(n-1):
        A[i,i+1] = A[i+1,i] = 1
    I = s.eye(n)
    J = s.diag(*[(-1)**i for i in range(n)])
    Z = I - A*A/4
    power = I
    p = 2*I
    for m in range(1,6):
        power = power*Z
        p = p - 2*c(m)*power
        assert 1-sum(c(j) for j in range(1,m+1)) == s.Rational(comb(2*m,m),4**m)
        Gm = I/2 + s.Rational(3,20)*J*p + A/5
        assert Gm == Gm.T
        assert 2*Gm[0,1] == s.Rational(2,5)
        assert all(Gm[i,j] == 0 for i in range(n) for j in range(n) if abs(i-j)>2*m)
print("n=2,5,12,19; m=1..5: exact pin 2/5, bandwidth <=2m, exact series-tail coefficient")
```
