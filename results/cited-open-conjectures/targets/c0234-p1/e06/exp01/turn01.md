```python
w = (3, 4, 2, 5, 1, 2, 5, 5, 5, 3, 1, 2, 4)
tail = tuple(a * (4 if j % 2 == 0 else 2) % 7 for j, a in enumerate(w))
word = w + tail
print("half | tail:", w, "|", tail)

def shear_product(seq):
    n = len(seq) + 1  # No product can have degree >= n.
    A = D = [1] + [0] * (n - 1)
    B = C = [0] * n
    def add_shift(f, a, g):
        return [f[0]] + [(f[i] + a * g[i - 1]) % 7 for i in range(1, n)]
    for j, a in enumerate(seq):
        if j % 2 == 0:
            B, D = add_shift(B, a, A), add_shift(D, a, C)
        else:
            A, C = add_shift(A, a, B), add_shift(C, a, D)
    return A, B, C, D

_, B, C, _ = shear_product(w)
print("B/X, C/X (ascending coefficients in Y):", B[1::2], C[1::2])
print("B+2C (X-degree: coefficient):",
      {i: v for i in range(len(B)) if (v := (B[i] + 2*C[i]) % 7)})
A, B, C, D = shear_product(word)
one, zero = [1] + [0]*12, [0]*13
print("full product = I mod X^13:",
      (A[:13], B[:13], C[:13], D[:13]) == (one, zero, zero, one))

def rhs(i, l, r):
    return r[0] * l[i-2] if i % 4 in (2, 3) else l[0] * r[i-2]

for k in (22, 21):
    l, r = [0]*(k+1), [0]*(k+1)
    vertices = []
    for j, a in enumerate(word):
        moving, fixed = (l, r) if j % 2 == 0 else (r, l)
        vertices.append(tuple(moving))
        moving[0] = (moving[0] + a) % 7
        for i in range(2, k+1):
            moving[i] = (rhs(i, l, r) - fixed[i]) % 7
            if moving is l and i == 2:
                l[1] = l[2]

    bad = 0
    for j, v in enumerate(vertices):
        u = vertices[(j+1) % 26]
        L, R = (v, u) if j % 2 == 0 else (u, v)
        bad += sum((L[i] + R[i] - rhs(i, L, R)) % 7 != 0
                   for i in range(2, k+1))
        assert L[1] == L[2] and R[1] == 0

    print(f"k={k}: final edge zero={not any(l) and not any(r)};"
          f" distinct (left,right)={(len(set(vertices[::2])), len(set(vertices[1::2])))};"
          f" failed adjacency equations={bad}/{26*(k-1)};"
          f" cyclic backtracks={sum(v == vertices[(j+2)%26] for j,v in enumerate(vertices))}")
```
