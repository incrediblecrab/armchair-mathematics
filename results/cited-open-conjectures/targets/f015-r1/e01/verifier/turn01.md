```python
from itertools import product
from functools import cache
import sympy as S

t = S.symbols("t")
corners = [(1, a, b) for a, b in product(range(2), repeat=2)]
V = S.Matrix([
    [v for j in range(11) for v in (c if j == i else (0, 0, 0))]
    for i in range(11) for c in corners
])
vertices = set(map(tuple, V.tolist()))
assert len(vertices) == 44
print("affine dimension:", V.rank() - 1)  # all vertices have degree one

# The diagonal (0,0)--(1,1) splits each square into these two triangles.
# Taking one triangle per block gives block-diagonal simplicial cone bases.
print("local cone determinants:", [
    S.Matrix([corners[i] for i in tri]).det()
    for tri in [(0, 1, 3), (0, 2, 3)]
])

@cache
def cycle_series(length, flip):
    # Transport around the cycle determines every block from the first.
    # After one circuit its x coordinate must return to its starting value.
    period = 2 if flip else 1
    z = t**(period * length)
    result = 0
    for r in range(period):
        counts = []
        for j in range(3):
            u = period*j + r
            counts.append(sum(
                not flip or x == u-x
                for x, y in product(range(u+1), repeat=2)
            ))
        # On each residue class the count is quadratic or lower:
        # y has u+1 choices; x has u+1, one, or zero choices.
        a, b, c = counts
        result += t**(length*r) * (
            a + (b-3*a)*z + (c-3*b+3*a)*z**2
        ) / (1-z)**3
    return S.cancel(result)

H = {}
classes = {}
for a, b, p, q in product(range(3), range(3), range(2), range(2)):
    perm = [3*((i//3+a) % 3) + (i%3+b) % 3 for i in range(9)] + [9, 10]
    flip = [0]*9 + [p, q]
    T = S.zeros(33)
    for i, j in enumerate(perm):
        T[3*j, 3*i] = T[3*j+2, 3*i+2] = 1
        T[3*j+1, 3*i+1] = 1-2*flip[i]
        T[3*j+1, 3*i] = flip[i]
    assert set(map(tuple, (V*T.T).tolist())) == vertices

    unseen = set(range(11))
    fixed_series = 1
    while unseen:
        i = min(unseen)
        length = parity = 0
        while i in unseen:
            unseen.remove(i)
            length += 1
            parity ^= flip[i]
            i = perm[i]
        fixed_series *= cycle_series(length, parity)

    # Reversing det(zI-T) gives det(I-tT) on the full homogenized lattice.
    det = sum(c*t**i for i, c in enumerate(T.charpoly().all_coeffs()))
    h = S.Poly(S.cancel(det * fixed_series), t, domain=S.ZZ)
    H[a, b, p, q] = h
    classes.setdefault((bool(a or b), p+q), set()).add(h.as_expr())

for key, values in sorted(classes.items()):
    assert len(values) == 1
    h = values.pop()
    print("(nonidentity translation, flips):", key,
          "H =", S.factor(h), "[t^3] =", h.coeff(t, 3))

mult = S.Poly(sum((-1)**(p+q) * h.as_expr()
                  for (a, b, p, q), h in H.items()) / len(H), t, domain=S.ZZ)
print("group size:", len(H), "multiplicity:", mult.as_expr())
print("ordinary quotient:", S.factor(S.cancel(H[0, 0, 0, 0].as_expr()/(1+t))))
```
