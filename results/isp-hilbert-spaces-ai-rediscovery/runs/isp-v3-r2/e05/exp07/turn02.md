```python
import itertools
import sympy as sp

kron = sp.kronecker_product
D = sp.Matrix([[1,-1],[1,-1]])
R = sp.Matrix([[0,1],[0,0]])
e = sp.Matrix([1,0])
h = sp.Matrix([1,1])
T = (kron(sp.eye(2),D) + kron(D+R/16,R)/4)/4
q = sp.Rational(1,4)
V = sp.Matrix.hstack(*(kron(h+q*sp.I**(2*s)*e,h+q*sp.I**s*e) for s in range(4)))
def check(A):
    assert A.applyfunc(sp.expand_complex).applyfunc(sp.simplify) == sp.zeros(*A.shape)
check(T*V - V*sp.diag(*(sp.I**s/16 for s in range(4))))
F = h*h.H + q**2*e*e.H
check(V*V.H/4-kron(F,F))

a = (1,2,4,8)
C = V*sp.diag(*a)*V.H
Z = 0
E = sp.zeros(4)
for r in range(5):
    for S in itertools.combinations(range(4),r):
        W = V[:,list(S)]
        G = (W.H*W).applyfunc(sp.expand_complex)
        w = sp.factor(G.det())*sp.prod(a[i] for i in S)
        Z += w
        if r:
            E += (w*(sp.eye(4)-W*G.inv()*W.H)).applyfunc(sp.expand_complex)
        else:
            E += w*sp.eye(4)
A = (sp.eye(4)+C).applyfunc(sp.expand_complex)
check(sp.Matrix([[Z-A.det()]]))
check(E*A-Z*sp.eye(4))
print("N=4: exact eigenvector, frame, and arbitrary-activity distance identities hold; Z =",Z)
```
