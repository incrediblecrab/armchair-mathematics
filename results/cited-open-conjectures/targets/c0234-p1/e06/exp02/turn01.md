```python
from itertools import zip_longest

w = (1,5,1,5,6,3,2,1,6,2,3,4,5,1,5,2)
word = w + tuple(-a % 7 for a in w)

# Coefficients in ascending powers of X; no truncation.
def add_shear(p, a, q):
    return [(u + a*v) % 7 for u, v in zip_longest(p, [0] + q, fillvalue=0)]

A, B, C, D = [1], [], [], [1]
for j, a in enumerate(w):
    if j % 2 == 0:
        B, D = add_shear(B, a, A), add_shear(D, a, C)
    else:
        A, C = add_shear(A, a, B), add_shear(C, a, D)

print("A, D in ascending powers of Y:", A[::2], D[::2])
print("A-D, nonzero (X-degree, coefficient):",
      [(i, (a-d) % 7) for i, (a, d) in enumerate(zip_longest(A, D, fillvalue=0))
       if (a-d) % 7])

def rhs(l, r, i):
    return r[0]*l[i-2] if i % 4 in (2, 3) else l[0]*r[i-2]

def support(v):
    return [(i, a) for i, a in enumerate(v) if a]

for k in (28, 27):
    l, r = [0]*(k+1), [0]*(k+1)
    vertices = []
    for j, a in enumerate(word):
        if j % 2 == 0:
            vertices.extend([("L", tuple(l)), ("R", tuple(r))])
            if j == 30:
                print("k =", k, "before last pair, L and R supports:", support(l), support(r))
            moving, fixed = l, r
        else:
            moving, fixed = r, l
        moving[0] = (moving[0] + a) % 7
        for i in range(2, k+1):
            moving[i] = (rhs(l, r, i) - fixed[i]) % 7
            if moving is l and i == 2:
                l[1] = l[2]

    failures = 0
    for j in range(32):
        side, u = vertices[j]
        _, v = vertices[(j+1) % 32]
        left, right = (u, v) if side == "L" else (v, u)
        assert left[1] == left[2] and right[1] == 0
        failures += sum((left[i] + right[i] - rhs(left, right, i)) % 7 != 0
                        for i in range(2, k+1))
    print("k =", k, "final L and R supports:", support(l), support(r),
          "distinct part-labelled vertices:", len(set(vertices)),
          "cyclic backtracks:", sum(vertices[j] == vertices[j-2] for j in range(32)),
          "failed incidence equations:", failures, "of", 32*(k-1))
```
