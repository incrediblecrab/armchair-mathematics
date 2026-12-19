```python
from sympy import Poly, symbols

p = 11
u = (8, 5, 8, 9, 8)
Z = [z % p for a in u for z in (7-a, a, 1, 2, 1)]
w = [1]
for z in Z[:-1]:
    w.append(pow(z * w[-1], -1, p))
h = Z[-1] * w[-1] % p
tail = [a * (pow(h, -1, p) if i % 2 == 0 else h) % p
        for i, a in enumerate(w)]
word = w + tail
print("half =", w, "wrap =", h, "tail =", tail)

x = symbols("X")
X = Poly(x, x, modulus=p)
one, zero = X**0, 0*X

def shear_product(letters):
    A, B, C, D = one, zero, zero, one
    for i, a in enumerate(letters):
        if i % 2 == 0:
            B, D = B + a*X*A, D + a*X*C
        else:
            A, C = A + a*X*B, C + a*X*D
    return A, B, C, D

A, B, C, D = shear_product(w)
print("B+hC =", (B+h*C).as_expr())
print("full product mod X^25 =",
      [f.rem(X**25).as_expr() for f in shear_product(word)])

def adjacent(l, r):
    return l[1] == l[2] and r[1] == 0 and all(
        (l[i] + r[i] - (r[0]*l[i-2] if i % 4 in (2, 3)
                         else l[0]*r[i-2])) % p == 0
        for i in range(2, len(l)))

for k in (45, 46):
    l, r = [0]*(k+1), [0]*(k+1)
    vertices = []
    for j, a in enumerate(word):
        left = j % 2 == 0
        moved, fixed = (l, r) if left else (r, l)
        vertices.append(tuple(moved))
        moved[0] = (moved[0] + a) % p
        for i in range(2, k+1):
            rhs = r[0]*l[i-2] if i % 4 in (2, 3) else l[0]*r[i-2]
            moved[i] = (rhs - fixed[i]) % p
            if left and i == 2:
                l[1] = l[2]

    L, R = vertices[::2], vertices[1::2]
    edges = sum(adjacent(L[i], R[i]) + adjacent(L[(i+1) % 25], R[i])
                for i in range(25))
    backtracks = sum(v == vertices[(i+2) % 50] for i, v in enumerate(vertices))
    print("k =", k, "final nonzero coordinates (left,right) =",
          ([i for i,a in enumerate(l) if a], [i for i,a in enumerate(r) if a]),
          "cyclic edges =", edges, "cyclic backtracks =", backtracks,
          "distinct (left,right) =", (len(set(L)), len(set(R))))
```
