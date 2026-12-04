```python
import sympy as s
a,b,c,d = v = s.symbols("a b c d")
X = -(a**2+b**3)
Z = a + 3*X*(a*c+b**2*d)
T = b + 2*X*(b*c-a*d)
Y,rem = s.div(-(X+Z**2+T**3), X**2, *v)
assert rem == 0
print("Y on a=b=0:", Y.subs({a:0,b:0}))
J = s.Matrix([X,Z,T]).jacobian(v)
D = []
for i in range(4):
    minor = (-1)**(3+i)*J[:,[j for j in range(4) if j!=i]].det()
    h,r = s.div(minor,X**2,*v)
    assert r == 0
    D.append(s.factor(h))
print("Delta on generators:", D)
print("reduced Groebner basis of coefficient ideal:", list(s.groebner(D,*v,order='grevlex')))
print("Jacobian in c,d:", s.factor(s.Matrix([Z,T]).jacobian([c,d]).det()/X**3), "* X^3")
```
