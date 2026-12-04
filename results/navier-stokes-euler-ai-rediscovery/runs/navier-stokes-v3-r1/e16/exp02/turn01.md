```python
import sympy as s
I = s.eye(3)
z = I[:, 2]
d = s.Matrix([0, 1, 1]) / s.sqrt(2)
J = s.Matrix([[0, 0, 0], [0, 0, -1], [0, 1, 0]])

# r^5 times the fourth derivative of 1/r, evaluated on the unit vector n.
def D4(n, i, j, k, l):
    a = (i, j, k, l)
    from itertools import combinations
    single = 0
    for p, q in combinations(range(4), 2):
        rem = [h for h in range(4) if h not in (p, q)]
        single += I[a[p], a[q]] * n[a[rem[0]]] * n[a[rem[1]]]
    double = I[i,j]*I[k,l] + I[i,k]*I[j,l] + I[i,l]*I[j,k]
    return 105*n[i]*n[j]*n[k]*n[l] - 15*single + 3*double

K = s.Matrix(3, 3, lambda i,j: D4(z,i,j,2,2))
H = s.Matrix(3, 3, lambda i,j: -D4(d,i,j,0,0))
# Two identical e_x swirl packets. Normalize m/(4*pi)=1 in H
# and integral(y_1^2*g(|y|))=1 in their signed velocity moments.
Md = -2*(J*H+(J*H).T)
theta = s.symbols('theta', real=True)
c, t = s.cos(theta), s.sin(theta)
Q = s.Matrix([[c,0,-t],[0,1,0],[t,0,c]])
M = 2*s.diag(0,1,1)
contract = lambda A,B: s.trigsimp(s.trace(A.T*B))
print("axial observation kernel:", K)
print("companion pressure Hessian:", H)
print("pair's mixed Euler stress derivative:", Md)
print("rotated quadratic coefficient:", contract(K,Q*M*Q.T))
print("rotated cubic coefficient:", contract(K,Q*Md*Q.T))
assert s.trigsimp(contract(K,Q*M*Q.T) - 24*(1-3*t**2)) == 0
assert s.trigsimp(contract(K,Q*Md*Q.T) + 1080*c**2) == 0
```
