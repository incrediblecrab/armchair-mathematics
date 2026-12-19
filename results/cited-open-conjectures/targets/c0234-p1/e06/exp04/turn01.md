```python
from math import prod
import numpy as np

def replay(q, k, word):
    L, R = [0] * (k + 1), [0] * (k + 1)
    vertices = []
    for t, u in enumerate(word):
        left = t % 2 == 0
        v, fixed = (L, R) if left else (R, L)
        vertices.append(tuple(v))
        v[0] = (v[0] + u) % q
        for i in range(2, k + 1):
            rhs = R[0] * L[i-2] if i % 4 in (2, 3) else L[0] * R[i-2]
            v[i] = (rhs - fixed[i]) % q
            if left and i == 2:
                L[1] = L[2]

    bad = 0
    for t, a in enumerate(vertices):
        b = vertices[(t + 1) % len(vertices)]
        l, r = (a, b) if t % 2 == 0 else (b, a)
        bad += int(l[1] != l[2] or r[1] != 0)
        for i in range(2, k + 1):
            rhs = r[0] * l[i-2] if i % 4 in (2, 3) else l[0] * r[i-2]
            bad += int((l[i] + r[i] - rhs) % q != 0)
    print("k, length, distinct(L,R), cyclic constraint failures, final nonzero coords(L,R):",
          k, len(word), (len(set(vertices[::2])), len(set(vertices[1::2]))),
          bad, (sum(map(bool, L)), sum(map(bool, R))))

def shift(f):
    return np.r_[0, f[:-1]]

def support(f):
    return {i: int(c) for i, c in enumerate(f) if c}

for q, d, b, c in [(13, 12, -1, 8), (17, 8, 1, 11)]:
    Z = [(pow(2, j, q) * a) % q for j in range(d) for a in (1, b, c)]
    n = len(Z)
    print("q, order(2), rotation scales by 2:", q,
          next(i for i in range(1, q) if pow(2, i, q) == 1),
          all(Z[(i+3) % n] == 2*z % q for i, z in enumerate(Z)))

    one = np.zeros(n + 1, dtype=np.int64)
    one[0] = 1
    zero = 0 * one
    A, B, C, D = one, zero, zero, one
    for z in Z:
        A, B, C, D = (shift(A)+B) % q, z*A % q, (shift(C)+D) % q, z*C % q
    print("ordered T product at 1 (row-major):", tuple(int(f.sum()) % q for f in (A,B,C,D)))
    print("trace polynomial {degree:coefficient}:", support((A+D) % q))
    print("two perfect matching products:", prod(Z[::2]) % q, prod(Z[1::2]) % q)

    w = [1]
    for z in Z[:-1]:
        w.append(pow(z*w[-1], -1, q))
    print("w:", w)
    print("Z_n, -1/(w_n*w_1):", Z[-1], -pow(w[-1]*w[0], -1, q) % q)

    A, B, C, D = one, zero, zero, one
    for i, u in enumerate(w):
        if i % 2 == 0:
            B, D = (B+u*shift(A)) % q, (D+u*shift(C)) % q
        else:
            A, C = (A+u*shift(B)) % q, (C+u*shift(D)) % q
    print("half-product A-D:", support((A-D) % q))
    word = w + [(-u) % q for u in w]
    for k in (2*n-5, 2*n-4):
        replay(q, k, word)
```
