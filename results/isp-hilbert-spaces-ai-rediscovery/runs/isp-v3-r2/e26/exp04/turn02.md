```python
import sympy as S

z = S.symbols("z")
U = S.Matrix([[0, 0, z], [1, 0, 0], [0, -1, 0]])
t, v = S.Matrix([1, 1, 1]), S.Matrix([1, -1, 1])

# A column is indexed by the chosen exponent digit k.
# h is the carry from lower digits; b is the carry to higher digits.
def transfer(left, right):
    M = [(left.dot(U**n * right) / 3).expand() for n in range(4)]
    assert all(S.degree(p, z) <= 1 for p in M if p != 0)
    return {(h, b): S.Matrix([M[k+h].coeff(z, b) for k in range(3)])
            for h in range(2) for b in range(2)}

assert transfer(t, t) == transfer(v, v)
for name, left, right in [("tt=vv", t, t), ("tv", t, v), ("vt", v, t)]:
    A = transfer(left, right)
    G = S.Matrix(2, 2, lambda h, b: A[h,b].dot(A[h,b]))
    print(name, "squared digit-array norms (incoming by outgoing carry):", G.tolist())
    expected = S.Matrix([[10, 1], [1, 10]]) if name == "tt=vv" else S.Matrix([[6, 5], [5, 6]])
    assert 9 * G == expected
```
