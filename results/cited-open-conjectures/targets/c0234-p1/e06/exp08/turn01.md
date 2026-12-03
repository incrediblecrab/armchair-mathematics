```python
from functools import reduce
from itertools import zip_longest

# Code a+7b denotes a+b*t, with t^2 = -1-4t over F7.
def pack(a, b):
    return a % 7 + 7 * (b % 7)

def add(x, y):
    return pack(x % 7 + y % 7, x // 7 + y // 7)

def neg(x):
    return pack(-(x % 7), -(x // 7))

def mul(x, y):
    a, b = x % 7, x // 7
    c, d = y % 7, y // 7
    return pack(a*c - b*d, a*d + b*c - 4*b*d)

inv = {x: next(y for y in range(1, 49) if mul(x, y) == 1)
       for x in range(1, 49)}

def plus(P, Q):
    return [add(a, b) for a, b in zip_longest(P, Q, fillvalue=0)]

def scale(s, P):
    return [mul(s, a) for a in P]

def terms(P):
    return {i: x for i, x in enumerate(P) if x}

def transfer_trace(weights):
    A, B, C, D = [1], [], [], [1]
    for s in weights:
        A, B, C, D = plus([0]+A, B), scale(s, A), plus([0]+C, D), scale(s, C)
    return terms(plus(A, D))

z = (4, 6, 2, 3, 2, 5, 3, 5, 6, 5, 1)
a, b, c, d = 1, 0, 0, 1
orbit = []
x = 7
for s in z:
    a, b, c, d = (-a-s*c) % 7, (-b-s*d) % 7, a, b
    orbit.append(x)
    x = add(6, neg(mul(s, inv[x])))
print("monodromy:", (a, b, c, d), "orbit:", orbit, "return:", x)
assert (a, b, c, d) == tuple(a * u * pow(2, -1, 7) % 7 for u in (2, 3, 4, 4))
assert a and x == orbit[0] and all(v >= 7 for v in orbit)
Z = [v for b in orbit for v in (add(6, neg(b)), b, 1)]
effective = [mul(b, add(6, neg(orbit[(i+1) % len(z)]))) for i, b in enumerate(orbit)]
tz, tZ = transfer_trace(z), transfer_trace(Z)
print("effective weights:", effective, "nonzero trace terms (degree:code):", tz, tZ)
assert tuple(effective) == z and tz == {11: 1} and tZ == {33: 1}

w = [1]
for s in Z[:-1]:
    w.append(inv[mul(s, w[-1])])
h = mul(Z[-1], w[-1])
A, B, C, D = [1], [], [], [1]
for i, s in enumerate(w):
    if i % 2 == 0:
        B, D = plus(B, [0]+scale(s, A)), plus(D, [0]+scale(s, C))
    else:
        A, C = plus(A, [0]+scale(s, B)), plus(C, [0]+scale(s, D))
identity = terms(plus(B, scale(h, C)))
product = reduce(mul, w, 1)
print("h:", h, "product:", product, "B+hC:", identity)
assert identity == {33: product}
tail = [mul(s, h if i % 2 else inv[h]) for i, s in enumerate(w)]
word = w + tail
print("half:", w, "tail:", tail)
assert len(word) == 66 and all(word)

def rhs(L, R, i):
    return mul(R[0], L[i-2]) if i % 4 in (2, 3) else mul(L[0], R[i-2])

for k in (61, 62):
    L, R = [0]*(k+1), [0]*(k+1)
    vertices = []
    for j, s in enumerate(word):
        moving, fixed = (L, R) if j % 2 == 0 else (R, L)
        vertices.append(tuple(moving))
        moving[0] = add(moving[0], s)
        for i in range(2, k+1):
            moving[i] = add(rhs(L, R, i), neg(fixed[i]))
            if moving is L and i == 2:
                L[1] = L[2]
    distinct = len({(i % 2, v) for i, v in enumerate(vertices)})
    bad_edges = []
    for j, v in enumerate(vertices):
        u = vertices[(j+1) % 66]
        l, r = (v, u) if j % 2 == 0 else (u, v)
        if l[1] != l[2] or r[1] != 0 or any(
            add(l[i], r[i]) != rhs(l, r, i) for i in range(2, k+1)
        ):
            bad_edges.append(j)
    backtracks = [j for j in range(66) if vertices[j] == vertices[(j+2) % 66]]
    print("k:", k, "final nonzero coordinates (L,R):",
          (sum(map(bool, L)), sum(map(bool, R))), "distinct:", distinct,
          "invalid cyclic edges:", bad_edges, "cyclic backtracks:", backtracks)
    assert not any(L) and not any(R) and distinct == 66 and not bad_edges and not backtracks
```
