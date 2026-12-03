```python
import itertools
import sympy as sp

N = 4
I = sp.eye(2)
D = sp.Matrix([[1,-1],[1,-1]])
R = sp.Matrix([[0,1],[0,0]])
kron = sp.kronecker_product
B1 = D + R/16
T = (kron(I,D) + kron(B1,R)/4)/4
e = sp.Matrix([1,0])
h = sp.Matrix([1,1])
q = sp.Rational(1,4)
V = sp.Matrix.hstack(*(kron(h+q*sp.I**(2*s)*e, h+q*sp.I**s*e) for s in range(N)))
assert T*V == V*sp.diag(*(sp.I**s/16 for s in range(N)))
F = h*h.H + q**2*e*e.H
assert (V*V.H/N-kron(F,F)).applyfunc(sp.simplify).is_zero_matrix

a = (1, 2, 4, 8)
C = V*sp.diag(*a)*V.H
Z = 0
E = sp.zeros(N)
for r in range(N+1):
    for S in itertools.combinations(range(N), r):
        W = V[:,list(S)]
        G = W.H*W
        w = sp.simplify(G.det()*sp.prod(a[i] for i in S))
        Z += w
        P = W*G.inv()*W.H if r else sp.zeros(N)
        E += w*(sp.eye(N)-P)
assert sp.simplify(Z-(sp.eye(N)+C).det()) == 0
assert (E/Z-(sp.eye(N)+C).inv()).applyfunc(sp.simplify).is_zero_matrix
print("Exact eigenvector factorization, common-activity frame, and arbitrary-activity distance identity verified for N=4. Z =", Z)
```
