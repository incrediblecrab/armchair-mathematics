```python
import sympy as S
z = S.symbols("z")
U = S.Matrix([[0, 0, z], [1, 0, 0], [0, -1, 0]])
tags = {"t": S.Matrix([1, 1, 1]), "v": S.Matrix([1, -1, 1])}
assert U**3 == -z*S.eye(3)
for left, a in tags.items():
    for right, b in tags.items():
        moments = [(a.dot(U**k*b)/3).expand() for k in range(3)]
        flat = [p.subs(z, 0) for p in moments]
        print(left+right, "wrapped:", moments, "flat squared sum:", sum(p*p for p in flat))
```

