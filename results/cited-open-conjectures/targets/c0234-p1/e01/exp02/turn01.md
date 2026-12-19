```python
from itertools import combinations
import sympy as S

c, x, y = S.symbols("c x y")
d = 2 - c
z = (1, -1, c, d, -1, 1, x, y)
matchings = [
    [I for I in combinations(range(8), j) if all((i + 1) % 8 not in I for i in I)]
    for j in range(5)
]
M = [S.expand(sum(S.prod(z[i] for i in I) for I in layer)) for layer in matchings]
print("M_0 through M_4 before choosing x,y:", M)
sub = {x: 2*d/(c-d), y: -2*c/(c-d)}
print("After choosing x,y:", [S.cancel(m.subs(sub)) for m in M])
counts = [len(layer) for layer in matchings]
print("Unit-weight integer coefficients:", counts, "mod 2:", [a % 2 for a in counts])

# Recover the half-pattern of color increments, including the wrap-edge sign.
weights = [S.cancel(S.sympify(a).subs(sub)) for a in z]
w = [S.Integer(1)]
for a in weights[:-1]:
    w.append(S.factor(1/(a*w[-1])))
assert S.cancel(weights[-1]*w[-1]*w[0]) == -1
print("Odd-characteristic half-pattern:", w)

def replay(half, reduce):
    """Rebuild the walk from the zero edge using adjacency (1) at k=12."""
    increments = list(half) + [-a for a in half]
    L = R = (0,) * 13
    left, right = [], []
    for u, v in zip(increments[::2], increments[1::2]):
        left.append(L)
        right.append(R)
        A = [reduce(L[0] + u)] + [0]*12
        for i in range(2, 13):
            rhs = R[0]*A[i-2] if i % 4 in (2, 3) else A[0]*R[i-2]
            A[i] = reduce(rhs - R[i])
            if i == 2:
                A[1] = A[2]
        B = [reduce(R[0] + v)] + [0]*12
        for i in range(2, 13):
            rhs = B[0]*A[i-2] if i % 4 in (2, 3) else A[0]*B[i-2]
            B[i] = reduce(rhs - A[i])
        L, R = tuple(A), tuple(B)
    assert L == R == (0,)*13
    return (len(set(left)), len(set(right)))

print("Symbolic replay: distinct left/right vertices, zero edge recovered:",
      replay(w, S.cancel))
print("Characteristic-two replay over the prime subfield:",
      replay([1]*8, lambda a: a % 2))

# F_7 has no primitive fourth root of unity. Check every allowed parameter.
for a in range(3, 7):
    half = []
    for entry in w:
        num, den = entry.subs(c, a).as_numer_denom()
        half.append(int(num)*pow(int(den), -1, 7) % 7)
    assert all(half)
    print("F_7: c =", a, "half-pattern =", half, "distinct left/right =",
          replay(half, lambda b: b % 7))
```
