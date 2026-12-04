```python
from itertools import permutations, product
import sympy as S

# Unnormalized curl eigenvectors; use the bilinear dot in Fourier convolution.
z = S.Matrix([0, 0, 1])
p, q, k = (3, 0, 0), (0, 4, 0), (-3, -4, 0)
v, sign = {}, {}
for a, s in ((p, 1), (q, 1), (k, -1)):
    for eps in (1, -1):
        b = tuple(eps*x for x in a)
        B = S.Matrix(b)
        v[b] = z + S.I*s*B.cross(z)/B.norm()
        sign[b] = s
        assert S.I*B.cross(v[b]) == s*B.norm()*v[b]

def transfer(a, b, c):
    # <Lambda u, u cross curl u>, with a+b+c=0
    return S.Matrix(a).norm()*sign[c]*S.Matrix(c).norm()*v[a].dot(v[b].cross(v[c]))

triads = [t for t in product(v, repeat=3) if all(sum(j) == 0 for j in zip(*t))]
assert set(triads) == set(permutations((p,q,k))) | set(permutations(tuple(tuple(-x for x in a) for a in (p,q,k))))
det = v[p].dot(v[q].cross(v[k]))
one = sum(transfer(*t) for t in permutations((p,q,k)))
assert one == 2*S.Matrix(k).norm()*(S.Matrix(q).norm()-S.Matrix(p).norm())*det
print("polarization determinant:", det)
print("symmetrized transfer for one orientation:", one)
print("full signed transfer, including reflected triad:", sum(transfer(*t) for t in triads))
```
