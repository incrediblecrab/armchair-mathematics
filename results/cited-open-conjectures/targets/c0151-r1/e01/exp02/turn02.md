```python
import sympy as s

a = s.symbols("a0:5")
z = s.symbols("z")
A = s.Matrix(5, 5, lambda i, j: int((i-j) % 5 in (1, 4)))
C = (A - s.ones(5)) * s.diag(*a)
N = sum(a)
m = sum(a[i]*a[(i+1)%5] for i in range(5))
E = sum(a[i]*a[(i+1)%5]*a[(i+3)%5] for i in range(5))
F = sum(s.prod(a[:i]+a[i+1:]) for i in range(5))
p = s.prod(a)
delta = N**2 - 4*m
checks = {}

checks["contrast quintic"] = (
    C.charpoly(z).as_expr()
    - (z**5 + N*z**4 + m*z**3 - E*z**2 - F*z + 3*p))
checks["degree deficit sum of squares"] = (
    N*delta - 4*E
    - sum(a[i]*(N-2*(a[(i-1)%5]+a[(i+1)%5]))**2 for i in range(5)))
checks["AM-GM comparison mE >= NF"] = (
    m*E - N*F
    - (sum((a[i]*a[(i+1)%5])**2*a[(i+3)%5] for i in range(5))-5*p))
assert s.expand(s.prod((a[i]*a[(i+1)%5])**2*a[(i+3)%5]
                       for i in range(5)) - p**5) == 0

# Rotate weights to (e,b,c,d,w), e minimal. Delete w, a neighbor of e.
e,b,c,d,w = a
t = b+c+d
checks["E after deletion"] = E.subs(w,0) - e*d*(b+c)
checks["AM-GM for deleted quotient"] = (
    2*e*t**2 - 8*E.subs(w,0) - 2*e*(d-b-c)**2)
shift = {x:x-e for x in a}
checks["remove minimum weight"] = (
    delta - delta.xreplace(shift) - (2*e*N-5*e**2))
checks["nonnegative shifted deficit"] = (
    delta.xreplace(shift) - (b+d-c-w)**2 - 4*(b-e)*(w-e))
checks["second-root margin"] = (
    (e+t)*(2*e*N-5*e**2) - 2*e*t**2
    - e*(e*(t-e)+2*(w-e)*(t+e)))

for name, expr in checks.items():
    rem = s.expand(expr)
    print(name, ":", rem)
    assert rem == 0

# Verify the last cancellation in the all-r bound:
# s+ <= 2*K*edges + r*P(C), P(C) < 3*delta/8.
r = s.symbols("r", positive=True)
K = 1 - 1/(2*r)
edges = r*m + r*(r-1)*N**2/2
margin = (r*N*K)**2 - (2*K*edges + 3*r*delta/8)
assert s.factor(margin - (r-2)*delta/8) == 0
print("Squared RHS minus energy upper bound = (r-2)*(N^2-4m)/8")
```
