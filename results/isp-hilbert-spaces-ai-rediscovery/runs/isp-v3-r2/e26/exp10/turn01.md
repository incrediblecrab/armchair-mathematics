```python
import sympy as S
I = S.eye(3)
N = S.Matrix([[0,0,0],[1,0,0],[0,-1,0]])
o = S.ones(3,1)
D = I + N - N**2
F = -I + N - 3*N**2
kron = S.kronecker_product
H = kron(F,F)
A, B = kron(H,I), kron(I,H)
v = kron(o,o,o)
avg = lambda x,y: (x.T*y)[0]/27
print("rational digit identity:", F*D == -I-N**2, "digit on 1:", list(F*o))
K = H-S.eye(9)
print("ranks of powers of H-I:",[(K**i).rank() for i in range(1,6)])
print("quadratic norm coefficients, one bond and adjacent bonds:",
      avg(A*v,A*v)+avg(v,A**2*v),
      2*(avg(A*v,B*v)+avg(v,A*B*v)))
print("adjacent summands separately:",avg(A*v,B*v),avg(v,A*B*v))
```
