```python
from collections import Counter, deque
from fractions import Fraction
from math import gcd
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form

# Simple-root coordinates, with the two long roots first.
C = np.array([[2,-1,0,0], [-1,2,-1,0], [0,-2,2,-1], [0,0,-1,2]], dtype=np.int64)
I = np.eye(4, dtype=np.int64)
S = [I - np.outer(I[:, i], C[i]) for i in range(4)]
J = I[:, ::-1] @ np.diag([2,2,1,1])
assert np.array_equal(J @ J, 2*I)
assert all(np.array_equal(J @ S[i], S[3-i] @ J) for i in range(4))

W = [(I, ())]
seen = {I.tobytes()}
for w, word in W:
    for i, s in enumerate(S):
        u = w @ s
        if u.tobytes() not in seen:
            seen.add(u.tobytes())
            W.append((u, word + (i+1,)))
roots = sorted({tuple(map(int, w[:, i])) for w, _ in W for i in range(4)})
assert (len(W), len(roots)) == (1152, 48)

# Rational torus types are W-conjugacy classes in WJ; the rational
# normalizer quotient is the stabilizer in W of the representative B.
x = sp.symbols("x")  # x=2^e, q=2*x^2, Ree Frobenius acts as x*J
qpol = 2*x**2
targets = {
    sp.expand(qpol**2+qpol+1+sgn*(qpol+1)*2*x): name
    for sgn, name in [(1, "m+"), (-1, "m-")]
}
targets[sp.expand(qpol**2-qpol+1)] = "n"
classified = set()
selected = {}
for w, word in W:
    B = w @ J
    if B.tobytes() in classified:
        continue
    orbit = {B.tobytes()}
    todo = deque([B])
    while todo:
        b = todo.popleft()
        for s in S:
            c = s @ b @ s
            if c.tobytes() not in orbit:
                orbit.add(c.tobytes())
                todo.append(c)
    assert not classified.intersection(orbit)
    classified.update(orbit)
    b = sp.Matrix(B.tolist())
    a = b.charpoly().all_coeffs()
    order = sum(v*x**i for i, v in enumerate(a))  # det(I-xB)
    if order not in targets:
        continue
    name = targets[order]
    assert name not in selected
    normalizer_index = len(W)//len(orbit)
    selected[name] = (b, normalizer_index)

    # If alpha vanishes on a rational torus element then B^j alpha
    # vanishes there too: x is a power of the characteristic. Thus the
    # odd part of this lattice index bounds the root kernel uniformly.
    indices = Counter()
    for alpha in roots:
        col = sp.Matrix(alpha)
        cols = [col]
        for j in range(3):
            cols.append(b*cols[-1])
        d = abs(int(sp.Matrix.hstack(*cols).det()))
        indices[d//(d & -d) if d else 0] += 1
    print(name, "word", word, "order", order, "normalizer index", normalizer_index,
          "odd root-orbit indices (index: number of roots)", dict(sorted(indices.items())))
assert len(classified) == 1152 and len(selected) == 3

for e in (1, 2, 3):
    t = 2**e
    q = 2*t*t
    H = q**12*(q*q-1)*(q-1)
    G = q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)
    mass = Fraction()
    for name in ("m+", "m-", "n"):
        b, k = selected[name]
        M = sp.eye(4)-t*b
        m = abs(int(M.det()))
        smith = tuple(abs(int(v)) for v in smith_normal_form(M, domain=sp.ZZ).diagonal())
        adj = M.adjugate()
        kernels = Counter(gcd(m, *map(int, adj*sp.Matrix(alpha))) for alpha in roots)
        h = gcd(H, m)
        assert smith == (1,1,1,m)
        assert all(h % d == 0 for d in kernels)
        assert (m-h) % k == 0
        mass += Fraction(m-h, k*m)
        print("q", q, name, "Smith", smith, "root kernels", dict(sorted(kernels.items())),
              "gcd with |H|", h, "selected regular classes", (m-h)//k)
    assert G % mass.denominator == 0
    print("q", q, "selected derangements", G*mass, "out of", G,
          "exact selected mass", mass, "excess over threshold", mass-Fraction(89,325))
print("proposed uniform bound", Fraction(6,37)+Fraction(3,19),
      "excess", Fraction(225,703)-Fraction(89,325))
```
