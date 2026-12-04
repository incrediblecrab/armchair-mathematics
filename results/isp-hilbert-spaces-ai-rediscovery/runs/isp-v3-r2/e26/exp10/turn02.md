```python
import sympy as S
q = S.symbols("q")
I = S.eye(3)
X = S.Matrix([[0,0,q],[1,0,0],[0,-1,0]])
R = ((-I-X**2)*(I+X-X**2).inv()).applyfunc(S.factor)
F = R.subs(q,0)
print("carry rational digit matrix:", R)
print("matrix correction divided by carry:", ((R-F)/q).applyfunc(S.factor))
print("constant digit column after carry:", (R*S.ones(3,1)).applyfunc(S.factor))
print("denominator determinant:", S.factor((I+X-X**2).det()))
print("nilpotent head norm bounds (max absolute row sums):")
D = S.kronecker_product(F,F)-S.eye(9)
for k in range(1,6):
    P = D**k
    print(k, max(sum(abs(v) for v in P.row(i)) for i in range(9)))
```
