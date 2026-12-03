```python
import sympy as s

a,b,r,p,q = s.symbols("a b r p q", positive=True)
n = s.symbols("n", integer=True)
x,t,c,d = s.symbols("x t c d", real=True)
A,B,e = r*a,r*b,r*a*b

# On the two normalized indicators of one marked pair, the shifted
# adjacency cross term has one positive and one negative direction.
w = s.sqrt(a*b)
C = s.Matrix([[0,w],[w,0]])
assert C*s.Matrix([1,-1]) == -w*s.Matrix([1,-1])
assert C*s.Matrix([1,1]) == w*s.Matrix([1,1])
# Adding the two all-ones clique blocks increases positive inertia by <= 2.
# Thus >= n-r-2 adjacency eigenvalues are <= -1. Among these, r-1
# pair contrasts have eigenvalue -1-w. Use w>=1.
tail_repeat = n-r-2 + (r-1)*(4-1)
print("repeat: tail square sum lower bound minus n-1:",
      s.expand(tail_repeat-(n-1)))

cells = [0,1,2,2,3]
H = s.Matrix(5,5,lambda i,j: int(i!=j and abs(cells[i]-cells[j])<=1))
z = s.Matrix([1,-2,1,1,-1])
rho = (z.T*H*z)[0]/z.dot(z)
print("four cells, duplicated marked vertex: Rayleigh =",rho,
      "; tail bound minus n-1 =",s.expand(n-4+rho**2-(n-1)))
P3 = s.Matrix([[0,1,0],[1,0,1],[0,1,0]])
assert (x*s.eye(3)-P3).det().expand() == x**3-2*x
print("at most three cells: n-3 twin eigenvalues -1, plus P3 gives tail >=",n-3+2)

X,Y = s.symbols("X Y", nonnegative=True)
slack = (p+s.Rational(1,2))*(X**2+Y**2)-p*X**2-2*X*Y
assert s.expand(slack-(X-2*Y)**2/2-(p-s.Rational(3,2))*Y**2)==0
print("unequal bridge, q>=p+2, p>=2: shifted second <= p+1/2;",
      "n-2 minus resulting tail requirement =",q-p-2)
print("unequal bridge, q=p+1: sign supports give shifted second <=p;",
      "n-2 minus resulting tail requirement =",0)

# Equal cliques, fixed cut: c must be unrestricted since it is negative.
D = e*t+c*t**2
F = ((1-t*D)*(e+c*t))**2-a*b*(A-D)*(B-D)
assert s.expand(F.subs(t,0))==0
c2 = s.factor(s.solve(s.diff(F,t).subs(t,0),c)[0])
D2 = s.factor((A*b**2+B*a**2)/8)
print("fixed cut: gap coefficients at 1/k and 1/k^2:",e,s.factor(c2-D2))

# Equal cliques, b/k = beta fixed in (0,1/r]. The compression gives
# 0 <= d = k-(lambda_2+1) <= r*a*beta. The limiting quartic has
# a unique nonnegative root, so no numerical root selection is needed.
beta = s.symbols("beta",positive=True)
F0 = (d**2*(1-t*d)**2 - a*beta*(A-d)*(r*beta-t*d)).subs(t,0)
d0 = A*beta*(s.sqrt(beta**2+4)-beta)/2
assert s.simplify(F0.subs(d,d0)) == 0
f = (1-t)**(-s.Rational(1,2))
g = (1+beta-t)**(-s.Rational(1,2))
h = (1+(a-1)*t)**(-s.Rational(1,2))
twice_deficit = (A*(1-t*A)*(f-g)**2
                 +r*beta*(1-r*beta)*(f-h)**2/t
                 +A*beta*(g-h)**2)
def0 = A*(s.sqrt(1+beta)-1)**2/2
assert s.simplify(s.limit(twice_deficit,t,0)-2*def0)==0
print("proportional cut: limits k-(lambda2+1) =",d0,"; k-R =",def0)
print("gap limit divided by r*a*beta is at least 1/2-1/8 =",
      s.Rational(1,2)-s.Rational(1,8),
      "since sqrt(4+beta^2)-beta>=1 and (sqrt(1+beta)-1)^2<=beta^2/4.")
```
