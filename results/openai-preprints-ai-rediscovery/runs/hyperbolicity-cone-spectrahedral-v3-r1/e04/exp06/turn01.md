```python
import sympy as S
from itertools import combinations
from functools import reduce
from operator import mul

I = S.eye(4)
Qi = S.Matrix([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]])
Qj = S.Matrix([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]])
Qk = Qi*Qj
V = S.Matrix.vstack(I, Qi, Qj)/S.sqrt(3)
kron = S.kronecker_product
def eq(A, B):
    return all(S.expand(u) == 0 for u in A-B)

a,b,c,d,f,g = S.symbols("a b c d f g")
B = S.Matrix([[a,d,f],[d,b,g],[f,g,c]])
assert eq(V.T*V, I)
assert eq(V.T*kron(B,I)*V, B.trace()*I/3)
P = V*V.T
Z = S.eye(12)-P
assert P**2 == P and Z**2 == Z and P*Z == S.zeros(12)
assert P.rank() == 4 and Z.rank() == 8

x,y,u,s,z,w = S.symbols("x y u s z w")
L = S.diag(x+z,y+z,u+z)+s*S.ones(3)
F = L.det().expand()
assert eq(V.T*kron(L.adjugate(),I)*V, F.diff(z)*I/3)
K = kron(L,I)+(w-z)*P
assert K.subs({x:0,y:0,u:0,s:0,w:1,z:1}) == S.eye(12)
print("One-step certificate: adjugate compression = (F_z/3) I4; ranks (w,z) = (4,8); K(e) = I12.")

# Determine the full compression space seen by a putative second split at w=z.
E1 = S.Matrix.vstack(Qi,I,S.zeros(4))/S.sqrt(2)
E2 = S.Matrix.vstack(Qj,Qk,2*I)/S.sqrt(6)
E = E1.row_join(E2)
assert eq(E.T*E,S.eye(8)) and eq(E*E.T,Z)
C = (2*g*I-2*f*Qi+2*d*Qj+(b-a)*Qk)/S.sqrt(12)
H = S.Matrix.vstack(((a+b)*I/2).row_join(C),
                    C.T.row_join((a+b+4*c)*I/6))
assert eq(E.T*kron(B,I)*E,H)

# Six actual positive definite L's at w=z=0 whose inverses span Sym_3.
rows = []
for t in (0,1):
    for D in (S.eye(3), S.diag(S.Rational(1,2),1,1), S.diag(1,S.Rational(1,2),1)):
        T = (D+t*S.ones(3)).inv()
        rows.append([T[i,j] for i,j in [(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]])
print("Inverse-span certificate determinant:", S.Matrix(rows).det())
assert S.Matrix(rows).det() != 0

def off(Q):
    return S.Matrix.vstack(S.zeros(4).row_join(Q), Q.T.row_join(S.zeros(4)))
G = [S.diag(I,-I)] + [off(Q) for Q in (I,Qi,Qj,Qk)]
assert all(T.T == T and T*T == S.eye(8) for T in G)
assert all(T*U == -U*T for T,U in combinations(G,2))
assert reduce(mul,G) == -S.eye(8)
h = [(a+b-2*c)/6,2*g/S.sqrt(12),-2*f/S.sqrt(12),2*d/S.sqrt(12),(b-a)/S.sqrt(12)]
assert eq(H-B.trace()*S.eye(8)/3, sum((r*T for r,T in zip(h,G)),S.zeros(8)))
assert S.Matrix(h).jacobian([a,b,c,d,f,g]).rank() == 5
print("Traceless residual compressions span five symmetric involutions with product -I8.")
```
