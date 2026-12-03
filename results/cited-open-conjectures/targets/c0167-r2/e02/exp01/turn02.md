```python
import sympy as s

p,q,r,a,b,x,t,c = s.symbols("p q r a b x t c", positive=True)
A,B = r*a,r*b
Q = s.Matrix([[p-A,A,0,0], [p-A,A,b,0],
              [0,a,B,q-B], [0,0,B,q-B]])
P = x**2*(x-p)*(x-q)-a*b*(x-p+A)*(x-q+B)
assert s.expand((x*s.eye(4)-Q).det()-P) == 0
print("Four nonempty cells: det of shifted quotient =",s.factor(Q.det()))

# An induced P4 with its third vertex duplicated as an adjacent twin.
cells = [0,1,2,2,3]
H = s.Matrix(5,5,lambda i,j: int(i != j and abs(cells[i]-cells[j]) <= 1))
z = s.Matrix([1,-2,1,1,-1])
rho = (z.T*H*z)[0]/z.dot(z)
print("Single rectangle with ab>=2, four cells: Rayleigh =",rho,
      "squared minus 3 =",rho**2-3)

# Two-edge-group contrasts have eigenvalue -1-sqrt(ab).
# Count only -1 eigenvalues, the negative contrasts, and one further
# eigenvalue <= -1 (or one extra -1 from an empty cell).
n = s.symbols("n",integer=True)
print("Repeated cut: residual square-sum lower bound minus (n-1) =",
      s.expand(n-2*r-2+4*(r-1)+1-(n-1)))

# On the hyperplane sum_{K_q} z=0 for an unequal single bridge:
X,Y = s.symbols("X Y", nonnegative=True)
E = (p+s.Rational(1,2))*(X**2+Y**2)-(p*X**2+2*X*Y)
assert s.expand(E-(X-2*Y)**2/2-(p-s.Rational(3,2))*Y**2) == 0
print("Single bridge compression slack = (X-2Y)^2/2 + (p-3/2)Y^2")

# Equal-clique asymptotics, t=1/k, with r,a,b fixed.
# Substitute d=k-(lambda_2+1)=rab*t+c*t^2 in P(k-d).
e = r*a*b
d = e*t+c*t**2
F = ((1-t*d)*(e+c*t))**2-a*b*(A-d)*(B-d)
assert s.simplify(F.subs(t,0)) == 0
c2 = s.factor(s.solve(s.diff(F,t).subs(t,0),c)[0])
def slope(h):
    return s.diff((1+h*t)**(-s.Rational(1,2)),t).subs(t,0)
D2 = s.factor((A*(slope(-1)-slope(b-1))**2 +
               B*(slope(-1)-slope(a-1))**2)/2)
print("k-(lambda_2+1): coefficients of t,t^2:",e,c2)
print("k-R: coefficient of t^2:",D2)
print("R-lambda_2-1: coefficients of t,t^2:",e,s.factor(c2-D2))
```
